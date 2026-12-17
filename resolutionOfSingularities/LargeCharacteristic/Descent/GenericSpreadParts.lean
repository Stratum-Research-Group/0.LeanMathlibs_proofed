import LargeCharacteristic.Descent.GenericData
import LargeCharacteristic.Foundations.DimensionFormula
import LargeCharacteristic.Foundations.PBasisFiniteType
import LargeCharacteristic.Foundations.PBasisFacts
import LargeCharacteristic.PBasisRegular

noncomputable section

namespace LargeCharacteristic

namespace Descent

open IsLocalRing

section LocalLift

variable {O : Type*} [CommRing O]

theorem genericSpread_weightedMonomialIdeal_le_span {e : ℕ} (Y : Fin e → O) (w : Fin e → ℝ)
    {a : ℝ} (ha : 0 < a) : weightedMonomialIdeal Y w a ≤ Ideal.span (Set.range Y) := by
  classical
  rw [weightedMonomialIdeal, Ideal.span_le]
  rintro g ⟨b, hb, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, b j ≠ 0 := by
    by_contra h
    push Not at h
    have : ∑ j, (b j : ℝ) * w j = 0 := Finset.sum_eq_zero fun j _ => by rw [h j]; simp
    linarith
  obtain ⟨r, hr⟩ : Y j ∣ ∏ i, Y i ^ b i :=
    (dvd_pow_self (Y j) hj).trans (Finset.dvd_prod_of_mem (fun i => Y i ^ b i) (Finset.mem_univ j))
  rw [hr]
  exact Ideal.mul_mem_right r _ (Ideal.subset_span ⟨j, rfl⟩)

theorem genericSpread_span_le_radical [Nontrivial O] {μ m e : ℕ} (x : Fin m → O) (Y : Fin e → O)
    (w : Fin e → ℝ)
    (hrel : ∀ i, ∃ c : ℕ → O, (∀ l, 1 ≤ l → l ≤ μ → c l ∈ weightedMonomialIdeal Y w l) ∧
      x i ^ μ + ∑ l ∈ Finset.Icc 1 μ, c l * x i ^ (μ - l) = 0) :
    Ideal.span (Set.range x ∪ Set.range Y) ≤ (Ideal.span (Set.range Y)).radical := by
  rw [Ideal.span_le]
  rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
  · obtain ⟨c, hc, hr⟩ := hrel i
    have hμ : μ ≠ 0 := by
      rintro rfl
      simp at hr
    refine ⟨μ, ?_⟩
    rw [eq_neg_of_add_eq_zero_left hr]
    refine neg_mem (Ideal.sum_mem _ fun l hl => ?_)
    obtain ⟨hl1, hl2⟩ := Finset.mem_Icc.mp hl
    refine Ideal.mul_mem_right _ _ (genericSpread_weightedMonomialIdeal_le_span Y w ?_ (hc l hl1 hl2))
    exact_mod_cast hl1
  · exact Ideal.le_radical (Ideal.subset_span ⟨j, rfl⟩)

private lemma genericSpread_ncard_range_le {α : Type*} {n : ℕ} (v : Fin n → α) :
    (Set.range v).ncard ≤ n := by
  rw [← Set.image_univ]
  exact (Set.ncard_image_le (Set.finite_univ)).trans (by simp [Set.ncard_univ])

theorem genericSpread_height_centre (k : Type*) [Field k] [IsDomain O] [IsLocalRing O]
    [IsNoetherianRing O] [Algebra k O] [Algebra.EssFiniteType k O] {μ : ℕ} {I : ℝ → Ideal O}
    {c : Ideal O} [c.IsPrime] {m e f : ℕ} {x : Fin m → O} {Y : Fin e → O} {u : Fin f → O}
    {w : Fin e → ℚ} (hL : IsInvariantLift μ I c x Y u w) :
    c.height = e ∧ IsRegularLocalRing (O ⧸ c) := by
  classical
  obtain ⟨-, hm, -, hdim, -, hc, hrel⟩ := hL
  have hrad := genericSpread_span_le_radical x Y (fun j => (w j : ℝ)) hrel
  rw [← hc] at hrad
  have hYc : Ideal.span (Set.range Y) ≤ c := by
    rw [hc]; exact Ideal.span_mono Set.subset_union_right
  have hmin : c ∈ (Ideal.span (Set.range Y)).minimalPrimes :=
    ⟨⟨inferInstance, hYc⟩, fun p ⟨hp, hYp⟩ _ => hrad.trans (hp.radical_le_iff.mpr hYp)⟩
  have hht : c.height ≤ e :=
    (Ideal.height_le_card_of_mem_minimalPrimes_span (Set.finite_range Y) hmin).trans
      (by exact_mod_cast genericSpread_ncard_range_le Y)
  have : Nontrivial (O ⧸ c) :=
    Ideal.Quotient.nontrivial_iff.mpr (Ideal.IsPrime.ne_top inferInstance)
  have : IsLocalRing (O ⧸ c) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk c) Ideal.Quotient.mk_surjective
  have : IsLocalHom (Ideal.Quotient.mk c) :=
    Function.Surjective.isLocalHom _ Ideal.Quotient.mk_surjective
  have hmem : ∀ z : O, Ideal.Quotient.mk c z ∈ maximalIdeal (O ⧸ c) ↔ z ∈ maximalIdeal O := by
    intro z
    rw [mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff,
      isUnit_map_iff (Ideal.Quotient.mk c)]
  have hmax : maximalIdeal (O ⧸ c) =
      Ideal.span (Set.range fun i => Ideal.Quotient.mk c (u i)) := by
    apply le_antisymm
    · intro z hz
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
      have hz' : z ∈ maximalIdeal O := (hmem z).mp hz
      rw [← hm] at hz'
      have h1 := Ideal.mem_map_of_mem (Ideal.Quotient.mk c) hz'
      rw [Ideal.map_span] at h1
      refine (Ideal.span_le.mpr ?_) h1
      rintro _ ⟨y, hy, rfl⟩
      rcases hy with (hy | hy) | ⟨i, rfl⟩
      · have : y ∈ c := by rw [hc]; exact Ideal.subset_span (Or.inl hy)
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr this]; exact Ideal.zero_mem _
      · have : y ∈ c := by rw [hc]; exact Ideal.subset_span (Or.inr hy)
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr this]; exact Ideal.zero_mem _
      · exact Ideal.subset_span ⟨i, rfl⟩
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      refine (hmem (u i)).mpr ?_
      rw [← hm]
      exact Ideal.subset_span (Or.inr ⟨i, rfl⟩)
  have hsf : Submodule.spanFinrank (maximalIdeal (O ⧸ c)) ≤ f := by
    rw [hmax]
    exact (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range _)).trans
      (genericSpread_ncard_range_le _)
  have hdq : ringKrullDim (O ⧸ c) ≤ f := by
    rw [← maximalIdeal_height_eq_ringKrullDim]
    have := Ideal.height_le_spanFinrank (maximalIdeal (O ⧸ c)) (Ideal.IsPrime.ne_top inferInstance)
    have h2 : (maximalIdeal (O ⧸ c)).height ≤ f := this.trans (by exact_mod_cast hsf)
    exact_mod_cast h2
  have hformula := dimensionFormula_local k c
  rw [hdim] at hformula

  obtain ⟨a, ha⟩ : ∃ a : ℕ, c.height = a := by
    refine ⟨(c.height).toNat, (ENat.coe_toNat ?_).symm⟩
    exact ne_top_of_le_ne_top (ENat.coe_ne_top e) hht
  have h0 : (0 : WithBot ℕ∞) ≤ ringKrullDim (O ⧸ c) := ringKrullDim_nonneg_of_nontrivial
  obtain ⟨b, hb⟩ : ∃ b : ℕ, ringKrullDim (O ⧸ c) = b := by
    induction h : ringKrullDim (O ⧸ c) using WithBot.recBotCoe with
    | bot => rw [h] at h0; exact absurd h0 (by simp)
    | coe y =>
      induction y using ENat.recTopCoe with
      | top =>
        rw [h, ← WithBot.coe_natCast, WithBot.coe_le_coe] at hdq
        simp at hdq
      | coe b => exact ⟨b, rfl⟩
  rw [ha, hb] at hformula
  rw [hb] at hdq
  rw [ha] at hht
  have n1 : a + b = e + f := by exact_mod_cast hformula
  have n2 : b ≤ f := by exact_mod_cast hdq
  have n3 : a ≤ e := by exact_mod_cast hht
  refine ⟨by rw [ha]; congr 1; omega, ?_⟩
  refine IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ ?_
  rw [hb]
  have : b = f := by omega
  rw [this]
  exact_mod_cast hsf

end LocalLift

section Spread

variable {B : Type*} [CommRing B] (q : Ideal B) [q.IsPrime]

abbrev genericSpreadMap (s : B) (hs : s ∉ q) : Localization.Away s →+* Localization.AtPrime q :=
  IsLocalization.Away.lift s (IsLocalization.map_units (Localization.AtPrime q) (⟨s, hs⟩ : q.primeCompl))

theorem genericSpreadMap_algebraMap (s : B) (hs : s ∉ q) (b : B) :
    genericSpreadMap q s hs (algebraMap B (Localization.Away s) b) =
      algebraMap B (Localization.AtPrime q) b :=
  IsLocalization.Away.lift_eq s _ b

theorem genericSpreadMap_comp (s : B) (hs : s ∉ q) :
    (genericSpreadMap q s hs).comp (algebraMap B (Localization.Away s)) =
      algebraMap B (Localization.AtPrime q) :=
  IsLocalization.Away.lift_comp s _

theorem genericSpread_exists_away [IsNoetherianRing B] (S : Set (Localization.AtPrime q))
    (hS : S.Finite) : ∃ s₀ : B, s₀ ∉ q ∧ ∀ (s : B) (hs : s ∉ q), s₀ ∣ s →
      Function.Injective (genericSpreadMap q s hs) ∧ S ⊆ Set.range (genericSpreadMap q s hs) := by
  classical
  set O := Localization.AtPrime q
  obtain ⟨G, hG⟩ := Ideal.fg_of_isNoetherianRing (RingHom.ker (algebraMap B O))
  have hK : ∀ γ ∈ G, ∃ t : q.primeCompl, (t : B) * γ = 0 := by
    intro γ hγ
    have : γ ∈ RingHom.ker (algebraMap B O) := hG ▸ Ideal.subset_span hγ
    exact (IsLocalization.map_eq_zero_iff q.primeCompl O γ).mp this
  choose! tK htK using hK
  set t1 : B := ∏ γ ∈ G, (tK γ : B)
  have ht1 : t1 ∈ q.primeCompl := prod_mem fun γ _ => (tK γ).2
  have hkill' : ∀ β ∈ Ideal.span (G : Set B), t1 * β = 0 := by
    intro β hβK
    induction hβK using Submodule.span_induction with
    | mem γ hγ =>
      show (∏ γ ∈ G, (tK γ : B)) * γ = 0
      rw [← Finset.mul_prod_erase G (fun γ => (tK γ : B)) hγ, mul_comm (tK γ : B), mul_assoc,
        htK γ hγ, mul_zero]
    | zero => rw [mul_zero]
    | add x y _ _ hx hy => rw [mul_add, hx, hy, add_zero]
    | smul r x _ hx => rw [smul_eq_mul, mul_left_comm, hx, mul_zero]
  have hkill : ∀ β : B, algebraMap B O β = 0 → t1 * β = 0 := by
    intro β hβ
    exact hkill' β (by rw [hG]; exact hβ)
  have hnd : ∀ o : O, ∃ a : B × q.primeCompl, IsLocalization.mk' O a.1 a.2 = o :=
    fun o => IsLocalization.mk'_surjective q.primeCompl o
  choose nd hnd using hnd
  set t2 : B := ∏ o ∈ hS.toFinset, ((nd o).2 : B)
  have ht2 : t2 ∈ q.primeCompl := prod_mem fun o _ => (nd o).2.2
  refine ⟨t1 * t2, mul_mem ht1 ht2, fun s hs hdvd => ⟨?_, ?_⟩⟩
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨β, y, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers s) z
    have h1 : algebraMap B O β = 0 := by
      have := (IsLocalization.lift_mk'_spec _ β 0 _).mp hz
      rw [mul_zero] at this
      exact this
    obtain ⟨r, hr⟩ := hdvd
    rw [IsLocalization.mk'_eq_zero_iff]
    refine ⟨⟨s, Submonoid.mem_powers s⟩, ?_⟩
    change s * β = 0
    rw [hr, show t1 * t2 * r * β = t2 * r * (t1 * β) by ring, hkill β h1, mul_zero]
  · intro o ho
    obtain ⟨r', hr'⟩ : ((nd o).2 : B) ∣ s :=
      dvd_trans (Finset.dvd_prod_of_mem (fun o => ((nd o).2 : B)) (hS.mem_toFinset.mpr ho))
        (dvd_trans (dvd_mul_left t2 t1) hdvd)
    refine ⟨IsLocalization.mk' (Localization.Away s) ((nd o).1 * r')
      (⟨s, Submonoid.mem_powers s⟩ : Submonoid.powers s), ?_⟩
    refine (IsLocalization.lift_mk'_spec _ _ _ _).mpr ?_
    change algebraMap B O ((nd o).1 * r') = algebraMap B O s * o
    conv_rhs => rw [← hnd o]
    rw [hr', map_mul, map_mul, mul_comm (algebraMap B O ((nd o).2 : B)), mul_assoc,
      IsLocalization.mk'_spec', mul_comm]

theorem genericSpread_span_eq_comap (s : B) (hs : s ∉ q)
    (hinj : Function.Injective (genericSpreadMap q s hs)) {ι : Type*} [Fintype ι]
    (v : ι → Localization.Away s)
    (c : Ideal (Localization.AtPrime q))
    (hc : c = Ideal.span (Set.range fun i => genericSpreadMap q s hs (v i)))
    (G : Finset B) (hG : Ideal.span (G : Set B) = c.comap (algebraMap B (Localization.AtPrime q)))
    (a : B → ι → Localization.AtPrime q)
    (ha : ∀ γ ∈ G, ∑ i, a γ i * genericSpreadMap q s hs (v i) = algebraMap B _ γ)
    (hrange : ∀ γ ∈ G, ∀ i, a γ i ∈ Set.range (genericSpreadMap q s hs)) :
    Ideal.span (Set.range v) = c.comap (genericSpreadMap q s hs) := by
  classical
  set φ := genericSpreadMap q s hs
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, hc]
    exact Ideal.subset_span ⟨i, rfl⟩
  · have hgen : ∀ γ ∈ G, algebraMap B (Localization.Away s) γ ∈ Ideal.span (Set.range v) := by
      intro γ hγ
      choose pre hpre using hrange γ hγ
      have : algebraMap B (Localization.Away s) γ = ∑ i, pre i * v i := by
        apply hinj
        rw [map_sum, genericSpreadMap_algebraMap, ← ha γ hγ]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, hpre]
      rw [this]
      exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    have hB : ∀ β ∈ c.comap (algebraMap B (Localization.AtPrime q)),
        algebraMap B (Localization.Away s) β ∈ Ideal.span (Set.range v) := by
      intro β hβ
      rw [← hG] at hβ
      induction hβ using Submodule.span_induction with
      | mem γ hγ => exact hgen γ hγ
      | zero => rw [map_zero]; exact Ideal.zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact Ideal.add_mem _ hx hy
      | smul r x _ hx => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hx
    intro z hz
    obtain ⟨β, y, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers s) z
    rw [IsLocalization.mk'_eq_mul_mk'_one]
    refine Ideal.mul_mem_right _ _ (hB β ?_)
    rw [Ideal.mem_comap] at hz ⊢
    rw [IsLocalization.mk'_eq_mul_mk'_one, map_mul, genericSpreadMap_algebraMap] at hz
    have h2 := Ideal.mul_mem_right (φ (algebraMap B (Localization.Away s) (y : B))) c hz
    rw [mul_assoc, ← map_mul, IsLocalization.mk'_spec, map_one, map_one, mul_one] at h2
    exact h2

end Spread

section Spread2

variable {B : Type*} [CommRing B] (q : Ideal B) [q.IsPrime]

theorem genericSpread_height_comap (s : B) (hs : s ∉ q) (c : Ideal (Localization.AtPrime q)) :
    (c.comap (genericSpreadMap q s hs)).height = c.height := by
  rw [← IsLocalization.height_under (Submonoid.powers s) (c.comap (genericSpreadMap q s hs)),
    ← IsLocalization.height_under q.primeCompl c, Ideal.under, Ideal.under, Ideal.comap_comap,
    genericSpreadMap_comp]

theorem genericSpread_comap_le_map (s : B) (hs : s ∉ q) (c : Ideal (Localization.AtPrime q))
    (hc : c ≠ ⊤) : c.comap (genericSpreadMap q s hs) ≤ q.map (algebraMap B (Localization.Away s)) := by
  intro z hz
  obtain ⟨β, y, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers s) z
  rw [IsLocalization.mk'_eq_mul_mk'_one]
  refine Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ?_)
  rw [Ideal.mem_comap, IsLocalization.mk'_eq_mul_mk'_one, map_mul, genericSpreadMap_algebraMap] at hz
  have h2 := Ideal.mul_mem_right
    (genericSpreadMap q s hs (algebraMap B (Localization.Away s) (y : B))) c hz
  rw [mul_assoc, ← map_mul, IsLocalization.mk'_spec, map_one, map_one, mul_one] at h2
  have h3 : algebraMap B (Localization.AtPrime q) β ∈ IsLocalRing.maximalIdeal _ :=
    IsLocalRing.le_maximalIdeal hc h2
  exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ q β).mp h3

theorem genericSpread_algebraMapSubmonoid_eq {R : Type*} [CommRing R] (I J : Ideal R) [J.IsPrime]
    (hIJ : I ≤ J) :
    haveI : (J.map (Ideal.Quotient.mk I)).IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hIJ)
    Algebra.algebraMapSubmonoid (R ⧸ I) J.primeCompl = (J.map (Ideal.Quotient.mk I)).primeCompl := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    change Ideal.Quotient.mk I y ∉ J.map (Ideal.Quotient.mk I)
    rw [Ideal.mem_quotient_iff_mem hIJ]
    exact hy
  · intro hz
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨y, fun hy => hz ((Ideal.mem_quotient_iff_mem hIJ).mpr hy), rfl⟩

theorem genericSpread_isRegularLocalRing (Q₀ : Ideal B) [Q₀.IsPrime] (hQ₀ : Q₀ ≤ q)
    (hreg : IsRegularLocalRing (Localization.AtPrime q ⧸ Q₀.map (algebraMap B (Localization.AtPrime q)))) :
    haveI : (q.map (Ideal.Quotient.mk Q₀)).IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hQ₀)
    IsRegularLocalRing (Localization.AtPrime (q.map (Ideal.Quotient.mk Q₀))) := by
  haveI hqb : (q.map (Ideal.Quotient.mk Q₀)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hQ₀)
  have h1 : IsLocalization (q.map (Ideal.Quotient.mk Q₀)).primeCompl
      (Localization.AtPrime q ⧸ Q₀.map (algebraMap B (Localization.AtPrime q))) := by
    rw [← genericSpread_algebraMapSubmonoid_eq Q₀ q hQ₀]
    infer_instance
  let e := IsLocalization.algEquiv (q.map (Ideal.Quotient.mk Q₀)).primeCompl
    (Localization.AtPrime q ⧸ Q₀.map (algebraMap B (Localization.AtPrime q)))
    (Localization.AtPrime (q.map (Ideal.Quotient.mk Q₀)))
  exact IsRegularLocalRing.of_ringEquiv e.toRingEquiv

end Spread2

section PBasisSpread

universe u

variable {p : ℕ} [Fact p.Prime] {B : Type u} [CommRing B] [IsNoetherianRing B]

theorem genericSpread_pBasis (k : Type u) [Field k] [CharP k p] [Algebra k B]
    [Algebra.FiniteType k B] (q : Ideal B) [q.IsPrime] (Q₀ : Ideal B) [Q₀.IsPrime] (hQ₀ : Q₀ ≤ q)
    (hreg : haveI : (q.map (Ideal.Quotient.mk Q₀)).IsPrime :=
        Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hQ₀)
      IsRegularLocalRing (Localization.AtPrime (q.map (Ideal.Quotient.mk Q₀)))) :
    ∃ γ : B, γ ∉ q ∧ ∀ s : B, γ ∣ s → s ∉ q → ∀ P : Ideal (Localization.Away s),
      P = Q₀.map (algebraMap B (Localization.Away s)) →
      IsIntegrallyClosed (Localization.Away s ⧸ P) ∧
      ∃ (ι : Type u) (b : ι → Localization.Away s ⧸ P) (Z : Set ι), IsPBasis p b ∧ Z.Finite ∧
        (q.map (algebraMap B (Localization.Away s))).map (Ideal.Quotient.mk P) =
          Ideal.span (b '' Z) ∧
        IsPBasis p fun i : (Zᶜ : Set ι) => Ideal.Quotient.mk (Ideal.span (b '' Z)) (b i) := by
  classical
  have hp := (Fact.out : p.Prime)
  haveI hqb : (q.map (Ideal.Quotient.mk Q₀)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hQ₀)
  obtain ⟨Bk, -, hBk⟩ := PBasis.exists_isPBasis_superset (p := p) (s := (∅ : Set k))
    (isPIndependent_of_isEmpty hp.ne_zero _)
  obtain ⟨g₀, hg₀, hdom, B₀, e', h, sv, zv, hPB, hz, hPBq⟩ :=
    IsPBasis.exists_isPBasis_away_of_isRegularLocalRing hBk (q.map (Ideal.Quotient.mk Q₀)) hreg
  obtain ⟨γ, rfl⟩ := Ideal.Quotient.mk_surjective g₀
  refine ⟨γ, fun hγ => hg₀ (Ideal.mem_map_of_mem _ hγ), ?_⟩
  intro s hγs hs P hP
  subst hP
  have hdisj : Disjoint ((Submonoid.powers s : Submonoid B) : Set B) (Q₀ : Set B) := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hn
    exact hs (hQ₀ (Ideal.IsPrime.mem_of_pow_mem ‹Q₀.IsPrime› n hn))
  haveI hIprime : ((Q₀.map (algebraMap B (Localization.Away s)))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers s) _ Q₀ ‹_› hdisj
  haveI : IsDomain (Localization.Away s ⧸ (Q₀.map (algebraMap B (Localization.Away s)))) := Ideal.Quotient.isDomain _
  haveI : CharP (Localization.Away s ⧸ (Q₀.map (algebraMap B (Localization.Away s)))) p := charP_of_injective_algebraMap (algebraMap k (Localization.Away s ⧸ (Q₀.map (algebraMap B (Localization.Away s))))).injective p
  haveI : CharP (Localization.Away (Ideal.Quotient.mk Q₀ γ)) p := charP_of_injective_algebraMap (algebraMap k (Localization.Away (Ideal.Quotient.mk Q₀ γ))).injective p
  have hunitγ : IsUnit (algebraMap (B ⧸ Q₀) (Localization.Away s ⧸ (Q₀.map (algebraMap B (Localization.Away s)))) (Ideal.Quotient.mk Q₀ γ)) := by
    rw [Ideal.Quotient.algebraMap_quotient_map_quotient]
    obtain ⟨r, hr⟩ := hγs
    have h1 : algebraMap B (Localization.Away s) (γ * r) = algebraMap B (Localization.Away s) s := congrArg _ hr.symm
    have hu : IsUnit (algebraMap B (Localization.Away s) (γ * r)) := by
      rw [h1]; exact IsLocalization.Away.algebraMap_isUnit s
    rw [map_mul] at hu
    exact (isUnit_of_mul_isUnit_left hu).map _
  letI : Algebra (Localization.Away (Ideal.Quotient.mk Q₀ γ)) (Localization.Away s ⧸ (Q₀.map (algebraMap B (Localization.Away s)))) := (IsLocalization.Away.lift (Ideal.Quotient.mk Q₀ γ) hunitγ).toAlgebra
  haveI : IsScalarTower (B ⧸ Q₀) (Localization.Away (Ideal.Quotient.mk Q₀ γ)) (Localization.Away s ⧸ (Q₀.map (algebraMap B (Localization.Away s)))) :=
    IsScalarTower.of_algebraMap_eq fun x => (IsLocalization.Away.lift_eq _ hunitγ x).symm
  haveI hTN : IsLocalization (Submonoid.powers (Ideal.Quotient.mk Q₀ γ) ⊔
      Algebra.algebraMapSubmonoid (B ⧸ Q₀) (Submonoid.powers s)) (Localization.Away s ⧸ (Q₀.map (algebraMap B (Localization.Away s)))) :=
    IsLocalization.of_le (Algebra.algebraMapSubmonoid (B ⧸ Q₀) (Submonoid.powers s)) _ le_sup_right (by
      intro r hr
      obtain ⟨a, ha, b', hb', rfl⟩ := Submonoid.mem_sup.mp hr
      rw [map_mul]
      refine IsUnit.mul ?_ (IsLocalization.map_units _ ⟨b', hb'⟩)
      obtain ⟨n, rfl⟩ := ha
      rw [map_pow]
      exact hunitγ.pow n)
  haveI hTR1 : IsLocalization (Submonoid.map (algebraMap (B ⧸ Q₀) (Localization.Away (Ideal.Quotient.mk Q₀ γ))) (Submonoid.powers
      (Ideal.Quotient.mk Q₀ γ) ⊔ Algebra.algebraMapSubmonoid (B ⧸ Q₀) (Submonoid.powers s))) (Localization.Away s ⧸ (Q₀.map (algebraMap B (Localization.Away s)))) :=
    IsLocalization.isLocalization_of_submonoid_le (Localization.Away (Ideal.Quotient.mk Q₀ γ)) (Localization.Away s ⧸ (Q₀.map (algebraMap B (Localization.Away s))))
      (Submonoid.powers (Ideal.Quotient.mk Q₀ γ)) _ le_sup_left
  have hbT := IsPBasis.isLocalization hPB (Submonoid.map (algebraMap (B ⧸ Q₀) (Localization.Away (Ideal.Quotient.mk Q₀ γ))) (Submonoid.powers
      (Ideal.Quotient.mk Q₀ γ) ⊔ Algebra.algebraMapSubmonoid (B ⧸ Q₀) (Submonoid.powers s))) (Localization.Away s ⧸ (Q₀.map (algebraMap B (Localization.Away s))))
  have hspan : Ideal.span ((fun i => algebraMap (Localization.Away (Ideal.Quotient.mk Q₀ γ)) (Localization.Away s ⧸ (Q₀.map (algebraMap B (Localization.Away s)))) (Sum.elim (Sum.elim
      (fun i : B₀ => algebraMap k (Localization.Away (Ideal.Quotient.mk Q₀ γ)) ((i : Bk) : k)) (fun j => algebraMap (B ⧸ Q₀) (Localization.Away (Ideal.Quotient.mk Q₀ γ)) (sv j)))
      (fun j => algebraMap (B ⧸ Q₀) (Localization.Away (Ideal.Quotient.mk Q₀ γ)) (zv j)) i)) '' Set.range Sum.inr) =
      ((q.map (Ideal.Quotient.mk Q₀)).map (algebraMap (B ⧸ Q₀) (Localization.Away (Ideal.Quotient.mk Q₀ γ)))).map (algebraMap (Localization.Away (Ideal.Quotient.mk Q₀ γ)) (Localization.Away s ⧸ (Q₀.map (algebraMap B (Localization.Away s))))) := by
    rw [← hz, Ideal.map_span, ← Set.range_comp, ← Set.range_comp]
    rfl
  have hqT : (q.map (algebraMap B (Localization.Away s))).map (Ideal.Quotient.mk (Q₀.map (algebraMap B (Localization.Away s)))) =
      ((q.map (Ideal.Quotient.mk Q₀)).map (algebraMap (B ⧸ Q₀) (Localization.Away (Ideal.Quotient.mk Q₀ γ)))).map (algebraMap (Localization.Away (Ideal.Quotient.mk Q₀ γ)) (Localization.Away s ⧸ (Q₀.map (algebraMap B (Localization.Away s))))) := by
    rw [Ideal.map_map, Ideal.map_map, Ideal.map_map]
    congr 1
    refine RingHom.ext fun x => ?_
    simp only [RingHom.comp_apply]
    rw [← IsScalarTower.algebraMap_apply (B ⧸ Q₀) (Localization.Away (Ideal.Quotient.mk Q₀ γ)) (Localization.Away s ⧸ (Q₀.map (algebraMap B (Localization.Away s)))), Ideal.Quotient.algebraMap_quotient_map_quotient]
  refine ⟨?_, _, _, Set.range Sum.inr, hbT, Set.finite_range _, by rw [hqT, hspan], ?_⟩
  · exact IsIntegrallyClosed.of_localization_maximal fun p' _ _ =>
      PBasisRegular.isIntegrallyClosed hbT p'
  · rw [hspan]
    haveI hJprime : ((q.map (Ideal.Quotient.mk Q₀)).map (algebraMap (B ⧸ Q₀) (Localization.Away (Ideal.Quotient.mk Q₀ γ)))).IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers (Ideal.Quotient.mk Q₀ γ)) _
        _ hqb (by
          rw [Set.disjoint_left]
          rintro _ ⟨n, rfl⟩ hn
          exact hg₀ (Ideal.IsPrime.mem_of_pow_mem hqb n hn))
    haveI : IsDomain ((Localization.Away (Ideal.Quotient.mk Q₀ γ)) ⧸ ((q.map (Ideal.Quotient.mk Q₀)).map (algebraMap (B ⧸ Q₀) (Localization.Away (Ideal.Quotient.mk Q₀ γ))))) := Ideal.Quotient.isDomain _
    haveI : CharP ((Localization.Away (Ideal.Quotient.mk Q₀ γ)) ⧸ ((q.map (Ideal.Quotient.mk Q₀)).map (algebraMap (B ⧸ Q₀) (Localization.Away (Ideal.Quotient.mk Q₀ γ))))) p :=
      charP_of_injective_algebraMap (algebraMap k ((Localization.Away (Ideal.Quotient.mk Q₀ γ)) ⧸ ((q.map (Ideal.Quotient.mk Q₀)).map (algebraMap (B ⧸ Q₀) (Localization.Away (Ideal.Quotient.mk Q₀ γ)))))).injective p
    have h2 := IsPBasis.isLocalization hPBq
      (Algebra.algebraMapSubmonoid ((Localization.Away (Ideal.Quotient.mk Q₀ γ)) ⧸ ((q.map (Ideal.Quotient.mk Q₀)).map (algebraMap (B ⧸ Q₀) (Localization.Away (Ideal.Quotient.mk Q₀ γ))))) (Submonoid.map (algebraMap (B ⧸ Q₀) (Localization.Away (Ideal.Quotient.mk Q₀ γ)))
        (Submonoid.powers (Ideal.Quotient.mk Q₀ γ) ⊔ Algebra.algebraMapSubmonoid (B ⧸ Q₀) (Submonoid.powers s))))
      ((Localization.Away s ⧸ (Q₀.map (algebraMap B (Localization.Away s)))) ⧸ ((q.map (Ideal.Quotient.mk Q₀)).map (algebraMap (B ⧸ Q₀) (Localization.Away (Ideal.Quotient.mk Q₀ γ)))).map (algebraMap (Localization.Away (Ideal.Quotient.mk Q₀ γ)) (Localization.Away s ⧸ (Q₀.map (algebraMap B (Localization.Away s))))))
    let eZ : (B₀ ⊕ Fin e') ≃ ((Set.range Sum.inr)ᶜ : Set ((B₀ ⊕ Fin e') ⊕ Fin h)) :=
      { toFun := fun a => ⟨Sum.inl a, by rintro ⟨j, hj⟩; exact Sum.inr_ne_inl hj⟩
        invFun := fun i => match i with
          | ⟨Sum.inl a, _⟩ => a
          | ⟨Sum.inr j, hi⟩ => absurd ⟨j, rfl⟩ hi
        left_inv := fun a => rfl
        right_inv := fun i => by
          obtain ⟨i, hi⟩ := i
          cases i with
          | inl a => rfl
          | inr j => exact absurd ⟨j, rfl⟩ hi }
    have h3 := h2.comp_equiv eZ.symm
    convert h3 using 1
    funext i
    obtain ⟨i, hi⟩ := i
    cases i with
    | inr j => exact absurd ⟨j, rfl⟩ hi
    | inl a =>
      cases a with
      | inl i0 => exact (Ideal.Quotient.algebraMap_quotient_map_quotient _).symm
      | inr j => exact (Ideal.Quotient.algebraMap_quotient_map_quotient _).symm

end PBasisSpread

section CommonDenominator

private lemma genericSpread_den_aux (r : ℚ) (hr : 0 ≤ r) (D : ℕ) (hD : r.den ∣ D) (hD0 : 0 < D) :
    ((r.num.toNat * (D / r.den) : ℕ) : ℚ) / D = r := by
  have hden : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
  have h1 : ((D / r.den : ℕ) : ℚ) = (D : ℚ) / r.den := Nat.cast_div hD hden
  have h2 : ((r.num.toNat : ℕ) : ℚ) = (r.num : ℚ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Rat.num_nonneg.mpr hr)]
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD0.ne'
  rw [Nat.cast_mul, h1, h2]
  rw [show (r.num : ℚ) * ((D : ℚ) / r.den) / D = r.num / r.den by field_simp]
  exact Rat.num_div_den r

theorem genericSpread_common_den {e : ℕ} (w : Fin e → ℚ) (hw : ∀ j, 0 < w j ∧ w j ≤ 1) :
    ∃ (N : ℕ) (n : Fin e → ℕ), 0 < N ∧ (∀ j, 0 < n j) ∧ (∀ j, n j ≤ N) ∧
      ∀ j, (n j : ℚ) / N = w j := by
  classical
  have hd : ∀ j, (w j).den ∣ ∏ i, (w i).den := fun j => Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  have hN : 0 < ∏ i, (w i).den := Finset.prod_pos fun i _ => (w i).den_pos
  have key : ∀ j, (((w j).num.toNat * ((∏ i, (w i).den) / (w j).den) : ℕ) : ℚ) /
      ((∏ i, (w i).den : ℕ) : ℚ) = w j :=
    fun j => genericSpread_den_aux (w j) (hw j).1.le _ (hd j) hN
  have hNq : (0 : ℚ) < ((∏ i, (w i).den : ℕ) : ℚ) := by exact_mod_cast hN
  refine ⟨∏ j, (w j).den, fun j => (w j).num.toNat * ((∏ i, (w i).den) / (w j).den), hN,
    fun j => ?_, fun j => ?_, key⟩
  · have h := key j
    rw [Nat.pos_iff_ne_zero]
    intro h0
    simp only at h0
    rw [h0, Nat.cast_zero, zero_div] at h
    exact (hw j).1.ne' h.symm
  · have h := key j
    have h1 : (((w j).num.toNat * ((∏ i, (w i).den) / (w j).den) : ℕ) : ℚ) ≤
        ((∏ i, (w i).den : ℕ) : ℚ) := by
      rw [← div_le_one hNq, h]; exact (hw j).2
    exact_mod_cast h1

end CommonDenominator

end Descent

end LargeCharacteristic

end
