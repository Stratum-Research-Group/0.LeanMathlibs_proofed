import LargeCharacteristic.Excellent.Defs
import LargeCharacteristic.PBasisResidue
import LargeCharacteristic.PBasisAway
import LargeCharacteristic.Taylor
import LargeCharacteristic.SeriesParameters
import LargeCharacteristic.Descent.GenericPsi
import LargeCharacteristic.Foundations.Ultraproduct
import LargeCharacteristic.Foundations.PBasisLifting
import LargeCharacteristic.Foundations.Substitution
import LargeCharacteristic.Invariant.GenericityLimit

noncomputable section

universe u

namespace LargeCharacteristic

namespace Excellent

open MvPowerSeries

theorem genericTay_leibniz_expand {σ k : Type*} [Fintype σ] [Field k] (L : MvPowerSeries σ k →+ k)
    (hL : ∀ f g, L (f * g) = constantCoeff f * L g + constantCoeff g * L f) (f : MvPowerSeries σ k) :
    L f = L (C (constantCoeff f)) +
      ∑ w, coeff (Finsupp.single w 1) f * L (X w) := by
  classical
  have hm : f - C (constantCoeff f) ∈ Ideal.span (Set.range (X : σ → MvPowerSeries σ k)) := by
    rw [← Descent.genericPsi_maximalIdeal_eq_span, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      MvPowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not, map_sub,
      constantCoeff_C, sub_self]
  obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hm
  have hf : f = C (constantCoeff f) + ∑ w, c w * X w := by rw [hc]; ring
  have hXL : ∀ w, L (c w * X w) = constantCoeff (c w) * L (X w) := fun w => by
    rw [hL, constantCoeff_X, zero_mul, add_zero]
  have hcoeff : ∀ v, coeff (Finsupp.single v 1) (∑ w, c w * X w) = constantCoeff (c v) := by
    intro v
    rw [map_sum, Finset.sum_eq_single v]
    · rw [X_def, coeff_mul_monomial, if_pos le_rfl, tsub_self, mul_one,
        coeff_zero_eq_constantCoeff_apply]
    · intro w _ hwv
      rw [X_def, coeff_mul_monomial, if_neg]
      intro h
      have := h w
      simp [hwv] at this
    · simp
  have hcf : ∀ w, coeff (Finsupp.single w 1) f = constantCoeff (c w) := by
    intro w
    conv_lhs => rw [hf]
    rw [map_add, coeff_C, if_neg, zero_add, hcoeff]
    intro h
    have := congrArg (fun d => d w) h
    simp at this
  conv_lhs => rw [hf]
  rw [map_add, map_sum]
  exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun w _ => by rw [hXL, hcf])

theorem genericTay_exists_pBasis {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] [CharP R p]
    (y : Ideal R) [y.IsPrime] :
    ∃ B : Set R, IsPBasis p fun r : B => algebraMap R y.ResidueField r := by
  classical
  have hp := (Fact.out : p.Prime)
  have : CharP y.ResidueField p := PBasis.charP_residueField y
  refine PBasis.exists_isPBasis_restrict (f := algebraMap R y.ResidueField) ?_
  intro c
  obtain ⟨q, rfl⟩ := IsLocalRing.residue_surjective c
  obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective y.primeCompl q
  set f := algebraMap R y.ResidueField
  have hs : f s ≠ 0 := by
    rw [Ne, Ideal.algebraMap_residueField_eq_zero]
    exact s.2
  have hc : IsLocalRing.residue _ (IsLocalization.mk' (Localization.AtPrime y) r s) * f s = f r := by
    rw [IsScalarTower.algebraMap_apply R (Localization.AtPrime y) y.ResidueField s,
      IsScalarTower.algebraMap_apply R (Localization.AtPrime y) y.ResidueField r]
    show IsLocalRing.residue _ _ * IsLocalRing.residue _ _ = IsLocalRing.residue _ _
    rw [← map_mul, IsLocalization.mk'_spec]
  refine ⟨Finsupp.single (Finsupp.single (r * (s : R) ^ (p - 1)) 1) (f s)⁻¹, ?_, ?_⟩
  · intro μ hμ i
    rw [Finsupp.mem_support_iff, Finsupp.single_apply] at hμ
    split_ifs at hμ with h
    · subst h
      rw [Finsupp.single_apply]
      have := hp.two_le
      split_ifs <;> omega
    · exact absurd rfl hμ
  · rw [PBasis.combination_single hp.ne_zero]
    simp only [PBasis.monomial, Finsupp.prod_single_index, pow_one, pow_zero]
    rw [eq_div_of_mul_eq hs hc, map_mul, map_pow, eq_div_iff hs, inv_pow]
    have hsp : f s ^ (p - 1) * f s = f s ^ p := by rw [← pow_succ, Nat.sub_add_cancel hp.one_le]
    have hsp0 : f s ^ p ≠ 0 := pow_ne_zero _ hs
    calc (f s ^ p)⁻¹ * (f r * f s ^ (p - 1)) * f s = (f s ^ p)⁻¹ * (f s ^ (p - 1) * f s) * f r := by
          ring
      _ = f r := by rw [hsp, inv_mul_cancel₀ hsp0, one_mul]

section Limit

variable {R : Type u} [CommRing R] {I : Type u} {U : Ultrafilter I}

theorem genericTay_mk_congr {K : I → Type*} [∀ i, Field (K i)] {a b : ∀ i, K i}
    (hab : ∀ᶠ i in (U : Filter I), a i = b i) : Ultraproduct.mk U K a = Ultraproduct.mk U K b := by
  apply Ideal.Quotient.eq.mpr
  show ∀ᶠ i in (U : Filter I), (a - b) i = 0
  filter_upwards [hab] with i hi
  simp [hi]

theorem genericTay_eventually_eq_of_mk {K : I → Type*} [∀ i, Field (K i)] {a b : ∀ i, K i}
    (hab : Ultraproduct.mk U K a = Ultraproduct.mk U K b) : ∀ᶠ i in (U : Filter I), a i = b i := by
  have h : ∀ᶠ i in (U : Filter I), (a - b) i = 0 := Ideal.Quotient.eq.mp hab
  filter_upwards [h] with i hi
  exact sub_eq_zero.mp hi

variable {x : I → PrimeSpectrum R} {σ : Type*}
  {ψ : ∀ i, Localization.AtPrime (x i).asIdeal →+* MvPowerSeries σ (x i).asIdeal.ResidueField}
  {Th : R →+* MvPowerSeries σ (Ultraproduct U fun i => (x i).asIdeal.ResidueField)}

theorem genericTay_th_X
    (hTh : ∀ r n, coeff n (Th r) = Ultraproduct.mk U _ fun i => coeff n (ψ i (algebraMap R _ r)))
    {r : R} {w : σ} (hr : ∀ᶠ i in (U : Filter I), ψ i (algebraMap R _ r) = X w) : Th r = X w := by
  classical
  ext n
  rw [hTh, genericTay_mk_congr (b := fun i => coeff n (X w : MvPowerSeries σ (x i).asIdeal.ResidueField))
    (by filter_upwards [hr] with i hi; rw [hi]), coeff_X]
  split_ifs with hn
  · simp only [coeff_X, if_pos hn]
    exact map_one _
  · simp only [coeff_X, if_neg hn]
    exact map_zero _

theorem genericTay_th_constantCoeff_ne_zero
    (hTh : ∀ r n, coeff n (Th r) = Ultraproduct.mk U _ fun i => coeff n (ψ i (algebraMap R _ r)))
    {a : R} (ha : ∀ᶠ i in (U : Filter I), a ∉ (x i).asIdeal) : constantCoeff (Th a) ≠ 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, hTh]
  apply genericity_mk_ne_zero U
  filter_upwards [ha] with i hi
  rw [coeff_zero_eq_constantCoeff_apply]
  have hu : IsUnit (algebraMap R (Localization.AtPrime (x i).asIdeal) a) :=
    IsLocalization.map_units _ (⟨a, hi⟩ : (x i).asIdeal.primeCompl)
  exact (MvPowerSeries.isUnit_iff_constantCoeff.mp (hu.map (ψ i))).ne_zero

end Limit

theorem genericTay_map_mem_span {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {h : ℕ}
    (z : Fin h → R) (t : Fin h → S) (hf : ∀ j, f (z j) = t j) {a : R}
    (ha : a ∈ Ideal.span (Set.range z)) : f a ∈ Ideal.span (Set.range t) := by
  have := Ideal.mem_map_of_mem f ha
  rwa [Ideal.map_span, ← Set.range_comp, show f ∘ z = t from funext hf] at this

theorem genericTay_exists_residueHom {R : Type u} [CommRing R] (y : Ideal R) [y.IsPrime] {σ k : Type*}
    [Field k] (Th : R →+* MvPowerSeries σ k) (hunit : ∀ a, a ∉ y → constantCoeff (Th a) ≠ 0)
    (hzero : ∀ a ∈ y, constantCoeff (Th a) = 0) :
    ∃ (ThL : Localization.AtPrime y →+* MvPowerSeries σ k) (j : y.ResidueField →+* k),
      ThL.comp (algebraMap R _) = Th ∧
      ∀ q, j (IsLocalRing.residue _ q) = constantCoeff (ThL q) := by
  have hunits : ∀ s : y.primeCompl, IsUnit (Th s) := fun s =>
    MvPowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 (hunit s s.2))
  let ThL : Localization.AtPrime y →+* MvPowerSeries σ k :=
    IsLocalization.lift (M := y.primeCompl) hunits
  have hcomp : ThL.comp (algebraMap R _) = Th := IsLocalization.lift_comp hunits
  have : IsLocalHom ((constantCoeff : MvPowerSeries σ k →+* k).comp ThL) := ⟨fun q hq => by
    by_contra hq'
    have hm : q ∈ y.map (algebraMap R (Localization.AtPrime y)) := by
      rw [Localization.AtPrime.map_eq_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      exact hq'
    have hmap : ThL q ∈ y.map Th := by
      have := Ideal.mem_map_of_mem ThL hm
      rwa [Ideal.map_map, hcomp] at this
    have hle : y.map Th ≤ RingHom.ker (constantCoeff : MvPowerSeries σ k →+* k) :=
      Ideal.map_le_iff_le_comap.2 fun a ha => hzero a ha
    rw [RingHom.comp_apply, hle hmap] at hq
    exact not_isUnit_zero hq⟩
  exact ⟨ThL, IsLocalRing.ResidueField.lift ((constantCoeff : MvPowerSeries σ k →+* k).comp ThL),
    hcomp, fun q => IsLocalRing.ResidueField.lift_residue_apply _ q⟩

theorem genericTay_glue {I : Type*} {U : Ultrafilter I} {K : I → Type*} [∀ i, Field (K i)]
    {σ T : Type*} [Fintype σ] (L : ∀ i, T → (MvPowerSeries σ (K i) →+ K i))
    (hL : ∀ᶠ i in (U : Filter I), ∀ t f g,
      L i t (f * g) = constantCoeff f * L i t g + constantCoeff g * L i t f) :
    ∃ L' : T → (MvPowerSeries σ (Ultraproduct U K) →+ Ultraproduct U K),
      (∀ t f g, L' t (f * g) = constantCoeff f * L' t g + constantCoeff g * L' t f) ∧
      ∀ t (F : ∀ i, MvPowerSeries σ (K i)) (G : MvPowerSeries σ (Ultraproduct U K)),
        (∀ n, coeff n G = Ultraproduct.mk U K fun i => coeff n (F i)) →
        L' t G = Ultraproduct.mk U K fun i => L i t (F i) := by
  classical
  obtain ⟨Φ₀, hΦ₀⟩ := ultraproduct_exists_powerSeriesHom (U := U) (K := K) σ
  let sec : Ultraproduct U K → ∀ i, K i := Function.surjInv Ideal.Quotient.mk_surjective
  have hsec : ∀ q, Ultraproduct.mk U K (sec q) = q := Function.surjInv_eq _
  let lift : MvPowerSeries σ (Ultraproduct U K) → ∀ i, MvPowerSeries σ (K i) :=
    fun G i n => sec (coeff n G) i
  have hlift : ∀ G n, coeff n G = Ultraproduct.mk U K fun i => coeff n (lift G i) := fun G n =>
    (hsec _).symm
  have hΦlift : ∀ G, Φ₀ (lift G) = G := fun G => by
    ext n
    rw [hΦ₀, ← hlift]
  let M : T → MvPowerSeries σ (Ultraproduct U K) → Ultraproduct U K :=
    fun t G => Ultraproduct.mk U K fun i => L i t (lift G i)
  have hrep : ∀ t (F : ∀ i, MvPowerSeries σ (K i)) (G : MvPowerSeries σ (Ultraproduct U K)),
      (∀ n, coeff n G = Ultraproduct.mk U K fun i => coeff n (F i)) →
      M t G = Ultraproduct.mk U K fun i => L i t (F i) := by
    intro t F G hG
    have hn : ∀ n, ∀ᶠ i in (U : Filter I), coeff n (lift G i) = coeff n (F i) := fun n =>
      genericTay_eventually_eq_of_mk (by rw [← hlift, hG])
    have h1 : ∀ᶠ i in (U : Filter I), ∀ w : σ,
        coeff (Finsupp.single w 1) (lift G i) = coeff (Finsupp.single w 1) (F i) :=
      Filter.eventually_all.2 fun w => hn _
    apply genericTay_mk_congr
    filter_upwards [hL, hn 0, h1] with i hLi h0 h1i
    rw [genericTay_leibniz_expand (L i t) (hLi t), genericTay_leibniz_expand (L i t) (hLi t) (F i),
      ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply, h0]
    exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun w _ => by rw [h1i w])
  have hadd : ∀ t G₁ G₂, M t (G₁ + G₂) = M t G₁ + M t G₂ := by
    intro t G₁ G₂
    rw [hrep t (lift G₁ + lift G₂) (G₁ + G₂) fun n => by
      rw [map_add, hlift G₁ n, hlift G₂ n, ← map_add]; rfl]
    rw [← map_add]
    congr 1
    funext i
    exact map_add _ _ _
  have hzero : ∀ t, M t 0 = 0 := by
    intro t
    rw [hrep t 0 0 fun n => by simp; exact (map_zero _).symm]
    rw [← map_zero (Ultraproduct.mk U K)]
    congr 1
    funext i
    exact map_zero _
  refine ⟨fun t => ⟨⟨M t, hzero t⟩, hadd t⟩, fun t G₁ G₂ => ?_, hrep⟩
  show M t (G₁ * G₂) = constantCoeff G₁ * M t G₂ + constantCoeff G₂ * M t G₁
  rw [hrep t (lift G₁ * lift G₂) (G₁ * G₂) fun n => by
    rw [← hΦlift G₁, ← hΦlift G₂, ← map_mul, hΦ₀, hΦlift, hΦlift]]
  rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply, hlift G₁ 0,
    hlift G₂ 0]
  show _ = Ultraproduct.mk U K _ * Ultraproduct.mk U K (fun i => L i t (lift G₂ i)) +
    Ultraproduct.mk U K _ * Ultraproduct.mk U K (fun i => L i t (lift G₁ i))
  rw [← map_mul, ← map_mul, ← map_add]
  apply genericTay_mk_congr
  filter_upwards [hL] with i hLi
  show L i t (lift G₁ i * lift G₂ i) =
    coeff 0 (lift G₁ i) * L i t (lift G₂ i) + coeff 0 (lift G₂ i) * L i t (lift G₁ i)
  rw [hLi t, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply]

theorem genericTay_le_order_sum {σ k ι : Type*} [Field k] (s : Finset ι) (f : ι → MvPowerSeries σ k)
    {N : ℕ∞} (hf : ∀ i ∈ s, N ≤ (f i).order) : N ≤ (∑ i ∈ s, f i).order :=
  Finset.sum_induction f (fun g => N ≤ g.order)
    (fun _ _ ha hb => le_trans (le_min ha hb) MvPowerSeries.min_order_le_add)
    (by simp [MvPowerSeries.order_zero]) hf

theorem genericTay_ringHom_ext {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [IsLocalRing A]
    {σ k : Type*} [Field k] [CharP k p] {ω₁ ω₂ : A →+* MvPowerSeries σ k} {h : ℕ} (z : Fin h → A)
    (hmax : IsLocalRing.maximalIdeal A = Ideal.span (Set.range z))
    (hz : ∀ m, ω₁ (z m) = ω₂ (z m)) (hz0 : ∀ m, constantCoeff (ω₁ (z m)) = 0)
    {β : Type*} (bt : β → A) (hb : IsPGenerating p fun i => IsLocalRing.residue A (bt i))
    (hbt : ∀ i, ω₁ (bt i) = ω₂ (bt i)) (hcc : ∀ a, constantCoeff (ω₁ a) = constantCoeff (ω₂ a)) :
    ω₁ = ω₂ := by
  classical
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hC : Function.Injective (MvPowerSeries.C : k →+* MvPowerSeries σ k) := fun x y hxy => by
    simpa using congrArg MvPowerSeries.constantCoeff hxy
  have : CharP (MvPowerSeries σ k) p := charP_of_injective_ringHom hC p
  have key : ∀ n : ℕ, ∀ a, (n : ℕ∞) ≤ (ω₁ a - ω₂ a).order := by
    intro n
    induction n with
    | zero => intro a; simp
    | succ n ih =>
      intro a
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [zero_add, Nat.cast_one, MvPowerSeries.one_le_order_iff_constCoeff_eq_zero, map_sub, hcc,
          sub_self]
      · obtain ⟨c, -, hc⟩ := hb (IsLocalRing.residue A a)
        have hd : ∀ μ, ∃ d : A, IsLocalRing.residue A d = c μ := fun μ =>
          IsLocalRing.residue_surjective (c μ)
        choose d hd using hd
        let a' : A := ∑ μ ∈ c.support, d μ ^ p * ∏ i ∈ μ.support, bt i ^ μ i
        have hres : a - a' ∈ IsLocalRing.maximalIdeal A := by
          rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero, ← hc]
          simp only [a', map_sum, map_mul, map_pow, map_prod, hd]
          rfl
        rw [hmax] at hres
        obtain ⟨r, hr⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hres
        have e : a = a' + ∑ m, r m * z m := by rw [hr]; ring
        have hω : ∀ ω : A →+* MvPowerSeries σ k, ω a = (∑ μ ∈ c.support,
            ω (d μ) ^ p * ∏ i ∈ μ.support, ω (bt i) ^ μ i) + ∑ m, ω (r m) * ω (z m) := fun ω => by
          conv_lhs => rw [e]
          simp only [a', map_add, map_sum, map_mul, map_pow, map_prod]
        have hdiff : ω₁ a - ω₂ a = (∑ μ ∈ c.support,
            (ω₁ (d μ) - ω₂ (d μ)) ^ p * ∏ i ∈ μ.support, ω₁ (bt i) ^ μ i) +
            ∑ m, (ω₁ (r m) - ω₂ (r m)) * ω₁ (z m) := by
          rw [hω ω₁, hω ω₂]
          simp only [← hbt, ← hz]
          rw [add_sub_add_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          simp only [← sub_mul, ← sub_pow_char]
        rw [hdiff]
        refine le_trans (le_min ?_ ?_) MvPowerSeries.min_order_le_add
        · refine genericTay_le_order_sum _ _ fun μ _ => ?_
          refine le_trans ?_ MvPowerSeries.le_order_mul
          refine le_trans ?_ le_self_add
          refine le_trans ?_ (MvPowerSeries.le_order_pow _)
          have h1 : ((n + 1 : ℕ) : ℕ∞) ≤ ((p * n : ℕ) : ℕ∞) := by
            exact_mod_cast (by nlinarith : n + 1 ≤ p * n)
          refine le_trans h1 ?_
          rw [Nat.cast_mul, ← nsmul_eq_mul]
          gcongr
          exact ih _
        · refine genericTay_le_order_sum _ _ fun m _ => ?_
          refine le_trans ?_ MvPowerSeries.le_order_mul
          rw [Nat.cast_add, Nat.cast_one]
          exact add_le_add (ih _) ((MvPowerSeries.one_le_order_iff_constCoeff_eq_zero).2 (hz0 m))
  ext1 a
  rw [← sub_eq_zero, ← MvPowerSeries.order_eq_top_iff, ENat.eq_top_iff_forall_ge]
  exact fun m => key m a

open MvPowerSeries

section Zorn

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharP K p] {ι : Type*}

theorem genericTay_exists_maximal (f : ι → K) (B₀ : Set ι)
    (h₀ : IsPIndependent p fun i : B₀ => f i) :
    ∃ B : Set ι, B₀ ⊆ B ∧ (IsPIndependent p fun i : B => f i) ∧
      ∀ i, f i ∈ PBasis.combSubfield (p := p) fun j : B => f j := by
  obtain ⟨B, hB₀, hB⟩ := zorn_subset_nonempty {B : Set ι | IsPIndependent p fun j : B => f j}
    (fun c hcS hc hne => ⟨⋃₀ c, PBasis.isPIndependent_sUnion_restrict f hc hne hcS,
      fun s hs => Set.subset_sUnion_of_mem hs⟩) B₀ h₀
  refine ⟨B, hB₀, hB.1, fun i => ?_⟩
  by_contra hi
  have hins := PBasis.isPIndependent_insert_restrict hB.1 hi
  have hsub : insert i B ⊆ B := hB.2 hins (Set.subset_insert i B)
  exact hi (PBasis.mem_combinations (⟨i, hsub (Set.mem_insert i B)⟩ : B))

end Zorn

theorem genericTay_leibniz_pow {p : ℕ} [Fact p.Prime] {σ k : Type*} [Field k] [CharP k p]
    (L : MvPowerSeries σ k →+ k)
    (hL : ∀ f g, L (f * g) = constantCoeff f * L g + constantCoeff g * L f) (f : MvPowerSeries σ k) :
    L (f ^ p) = 0 := by
  have hn : ∀ n : ℕ, L (f ^ (n + 1)) = (n + 1 : ℕ) * constantCoeff f ^ n * L f := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, hL, ih, map_pow]
      push_cast
      ring
  obtain ⟨n, hn'⟩ : ∃ n, p = n + 1 := ⟨p - 1, (Nat.sub_add_cancel (Fact.out : p.Prime).one_le).symm⟩
  rw [hn', hn, ← hn', CharP.cast_eq_zero, zero_mul, zero_mul]

theorem genericTay_leibniz_one {σ k : Type*} [Field k] (L : MvPowerSeries σ k →+ k)
    (hL : ∀ f g, L (f * g) = constantCoeff f * L g + constantCoeff g * L f) : L 1 = 0 := by
  have h : L 1 = L 1 + L 1 := by
    have := hL 1 1
    rwa [mul_one, show constantCoeff (1 : MvPowerSeries σ k) = 1 from map_one _, one_mul] at this
  linear_combination -h

theorem genericTay_exists_coefficientField {p : ℕ} [Fact p.Prime] {k K : Type*} [Field k] [CharP k p]
    [Field K] (j : K →+* k) {W : Type*} [Fintype W] {β : Type*} (b : β → K) (B₀ : Set β)
    (hB₀ : IsPIndependent p fun i : B₀ => j (b i)) (a : β → MvPowerSeries W k)
    (ha0 : ∀ i, constantCoeff (a i) = j (b i)) :
    ∃ i₂ : k →+* MvPowerSeries W k, (∀ c, constantCoeff (i₂ c) = c) ∧ ∀ i ∈ B₀, i₂ (j (b i)) = a i := by
  classical
  have hp := (Fact.out : p.Prime)
  have hC : Function.Injective (C : k →+* MvPowerSeries W k) := fun x y hxy => by
    simpa using congrArg constantCoeff hxy
  have : CharP (MvPowerSeries W k) p := charP_of_injective_ringHom hC p
  have : IsAdicComplete (IsLocalRing.maximalIdeal (MvPowerSeries W k)) (MvPowerSeries W k) :=
    Descent.genericPsi_isAdicComplete
  let g : B₀ ⊕ k → k := Sum.elim (fun i => j (b i)) id
  have hg : IsPGenerating p g := by
    intro c
    refine ⟨Finsupp.single (Finsupp.single (Sum.inr c) 1) 1, fun μ hμ i => ?_, ?_⟩
    · rw [Finsupp.mem_support_iff, Finsupp.single_apply] at hμ
      split_ifs at hμ with h
      · subst h
        rw [Finsupp.single_apply]
        have := hp.two_le
        split_ifs <;> omega
      · exact absurd rfl hμ
    · rw [PBasis.combination_single hp.ne_zero]
      simp [PBasis.monomial, Finsupp.prod_single_index, g]
  have h0 : IsPIndependent p fun ν : Set.range (Sum.inl : B₀ → B₀ ⊕ k) => g ν := by
    rw [← IsPIndependent.comp_equiv_iff (Equiv.ofInjective _ Sum.inl_injective)]
    exact hB₀
  obtain ⟨B, hB₀B, hBind, hBmax⟩ := genericTay_exists_maximal g _ h0
  have hB : IsPBasis p fun ν : B => g ν :=
    ⟨hBind, PBasis.isPGenerating_restrict hg B hBmax⟩
  let I := IsLocalRing.maximalIdeal (MvPowerSeries W k)
  have hmemI : ∀ f : MvPowerSeries W k, constantCoeff f = 0 → f ∈ I := fun f hf => by
    show f ∈ IsLocalRing.maximalIdeal _
    rw [← seriesMaximalIdeal_eq, mem_seriesMaximalIdeal]
    exact hf
  obtain ⟨φ, ⟨hφ1, hφ2⟩, -⟩ := hB.existsUnique_lift I ((Ideal.Quotient.mk I).comp C)
    (fun ν => Sum.elim (fun i : B₀ => a i) (fun c => C c) ν.1) (by
      rintro ⟨ν | c, hν⟩
      · apply Ideal.Quotient.eq.2
        apply hmemI
        simp [ha0, g]
      · rfl)
  refine ⟨φ, fun c => ?_, fun i hi => ?_⟩
  · have h : φ c - C c ∈ IsLocalRing.maximalIdeal _ := Ideal.Quotient.eq.1 (RingHom.congr_fun hφ1 c)
    rw [← seriesMaximalIdeal_eq, mem_seriesMaximalIdeal, map_sub, constantCoeff_C, sub_eq_zero] at h
    exact h
  · have hmem : (Sum.inl ⟨i, hi⟩ : B₀ ⊕ k) ∈ B := hB₀B ⟨⟨i, hi⟩, rfl⟩
    exact hφ2 ⟨_, hmem⟩

theorem genericTay_leibniz_prod {σ k ι : Type*} [Field k] (L : MvPowerSeries σ k →+ k)
    (hL : ∀ f g, L (f * g) = constantCoeff f * L g + constantCoeff g * L f) (s : Finset ι)
    (f : ι → MvPowerSeries σ k) (hf : ∀ i ∈ s, L (f i) = 0) : L (∏ i ∈ s, f i) = 0 :=
  Finset.prod_induction f (fun x => L x = 0)
    (fun x y hx hy => by rw [hL, hx, hy, mul_zero, mul_zero, add_zero])
    (genericTay_leibniz_one L hL) hf

theorem genericTay_leibniz_pow_of {σ k : Type*} [Field k] (L : MvPowerSeries σ k →+ k)
    (hL : ∀ f g, L (f * g) = constantCoeff f * L g + constantCoeff g * L f)
    {f : MvPowerSeries σ k} (hf : L f = 0) (n : ℕ) : L (f ^ n) = 0 := by
  have e : f ^ n = ∏ _i ∈ Finset.range n, f := by rw [Finset.prod_const, Finset.card_range]
  rw [e]
  exact genericTay_leibniz_prod L hL _ _ fun _ _ => hf

theorem genericTay_linearIndependent {p : ℕ} [Fact p.Prime] {k K : Type*} [Field k] [CharP k p]
    [Field K] (j : K →+* k) {h e : ℕ} {β : Type*} (b : β → K) (B₀ : Set β)
    (hmax : ∀ i, j (b i) ∈ PBasis.combSubfield (p := p) fun l : B₀ => j (b l))
    (a : β → MvPowerSeries (Fin h ⊕ Fin e) k) (ha0 : ∀ i, constantCoeff (a i) = j (b i))
    (i₂ : k →+* MvPowerSeries (Fin h ⊕ Fin e) k) (hi₂c : ∀ c, constantCoeff (i₂ c) = c)
    (hi₂ : ∀ i ∈ B₀, i₂ (j (b i)) = a i) [DecidableEq β]
    (hder : ∀ T : Finset β, ∃ L : T → (MvPowerSeries (Fin h ⊕ Fin e) k →+ k),
      (∀ t f g, L t (f * g) = constantCoeff f * L t g + constantCoeff g * L t f) ∧
      (∀ t m, L t (X (Sum.inl m)) = 0) ∧ ∀ t t' : T, L t (a t') = if t' = t then 1 else 0) :
    LinearIndependent k fun i : (B₀ᶜ : Set β) => fun k' : Fin e =>
      coeff (Finsupp.single (Sum.inr k') 1) (a i - i₂ (j (b i))) := by
  classical
  have hcomb : ∀ i, ∃ c : (B₀ →₀ ℕ) →₀ k, PBasis.combination p (fun l : B₀ => j (b l)) c = j (b i) :=
    fun i => by
      obtain ⟨c, -, hc⟩ := (PBasis.mem_combSubfield_iff _).1 (hmax i)
      exact ⟨c, hc⟩
  choose c hc using hcomb
  rw [linearIndependent_iff']
  intro T₀ g hg t ht
  let F₀ : Finset β := T₀.image Subtype.val ∪
    T₀.biUnion fun i => (c i).support.biUnion fun μ => μ.support.image Subtype.val
  obtain ⟨L, hL, hLX, hLa⟩ := hder F₀
  have htF : (t : β) ∈ F₀ := Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht)
  let tt : F₀ := ⟨t, htF⟩

  have hval : ∀ i ∈ T₀, L tt (a i - i₂ (j (b i))) = if i = t then 1 else 0 := by
    intro i hi
    have hiF : (i : β) ∈ F₀ := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)
    have h1 : L tt (a i) = if i = t then 1 else 0 := by
      have := hLa tt ⟨i, hiF⟩
      simp only [tt, Subtype.mk.injEq] at this
      rw [this]
      simp only [Subtype.val_inj]
    have h2 : L tt (i₂ (j (b i))) = 0 := by
      rw [← hc i]
      unfold PBasis.combination
      rw [Finsupp.sum, map_sum, map_sum]
      refine Finset.sum_eq_zero fun μ hμ => ?_
      rw [map_mul, hL, map_pow, genericTay_leibniz_pow (L tt) (hL tt), mul_zero, add_zero]
      unfold PBasis.monomial
      rw [Finsupp.prod, map_prod]
      refine mul_eq_zero_of_right _ (genericTay_leibniz_prod (L tt) (hL tt) _ _ fun l hl => ?_)
      rw [map_pow]
      refine genericTay_leibniz_pow_of (L tt) (hL tt) ?_ _
      rw [hi₂ l l.2]
      have hlF : (l : β) ∈ F₀ := Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, hi,
        Finset.mem_biUnion.2 ⟨μ, hμ, Finset.mem_image_of_mem _ hl⟩⟩)
      have := hLa tt ⟨l, hlF⟩
      rw [this, if_neg]
      intro hlt
      have hlt' : (l : β) = t := congrArg Subtype.val hlt
      exact t.2 (hlt' ▸ l.2)
    rw [map_sub, h1, h2, sub_zero]

  let φ : (Fin e → k) →ₗ[k] k :=
    { toFun := fun v => ∑ k', v k' * L tt (X (Sum.inr k'))
      map_add' := fun v w => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r v => by simp [Finset.mul_sum, mul_assoc] }
  have hφ : ∀ i ∈ T₀, φ (fun k' => coeff (Finsupp.single (Sum.inr k') 1) (a i - i₂ (j (b i)))) =
      if i = t then 1 else 0 := by
    intro i hi
    rw [← hval i hi, genericTay_leibniz_expand (L tt) (hL tt), Fintype.sum_sum_type]
    have hcc : constantCoeff (a i - i₂ (j (b i))) = 0 := by rw [map_sub, ha0, hi₂c, sub_self]
    simp only [hcc, map_zero, hLX, mul_zero, Finset.sum_const_zero, zero_add]
    rfl
  have := congrArg φ hg
  rw [map_sum, map_zero, Finset.sum_eq_single t] at this
  · rw [map_smul, hφ t ht, if_pos rfl, smul_eq_mul, mul_one] at this
    exact this
  · intro i hi hit
    rw [map_smul, hφ i hi, if_neg hit, smul_zero]
  · intro h
    exact absurd ht h

theorem genericTay_exists_complement {k M ι : Type*} [Field k] [AddCommGroup M] [Module k M]
    [FiniteDimensional k M] [Fintype ι] {v : ι → M} (hv : LinearIndependent k v) :
    ∃ (n : ℕ) (w : Fin n → M), LinearIndependent k (Sum.elim v w) ∧
      Fintype.card ι + n = Module.finrank k M := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (Submodule.span k (Set.range v))
  let bC := Module.finBasis k C
  refine ⟨Module.finrank k C, fun i => (bC i : M), ?_, ?_⟩
  · refine hv.sum_type (bC.linearIndependent.map' C.subtype (Submodule.ker_subtype C)) ?_
    have hspan : Submodule.span k (Set.range fun i => (bC i : M)) = C := by
      have : (Set.range fun i => (bC i : M)) = C.subtype '' Set.range bC := by
        rw [← Set.range_comp]; rfl
      rw [this, ← Submodule.map_span, bC.span_eq, Submodule.map_top, Submodule.range_subtype]
    rw [hspan]
    exact hC.disjoint
  · rw [← finrank_span_eq_card hv, Submodule.finrank_add_eq_of_isCompl hC]

theorem genericTay_coeff_sum_C_mul_X {σ k ι : Type*} [Field k] [Fintype ι] (c : ι → k)
    (f : ι → σ) (hf : Function.Injective f) (i : ι) :
    coeff (Finsupp.single (f i) 1) (∑ i', C (c i') * X (f i') : MvPowerSeries σ k) = c i := by
  classical
  rw [map_sum, Finset.sum_eq_single i]
  · rw [coeff_C_mul, coeff_X, if_pos rfl, mul_one]
  · intro i' _ hi'
    rw [coeff_C_mul, coeff_X, if_neg, mul_zero]
    intro h
    exact hi' (hf ((Finsupp.single_left_inj one_ne_zero).1 h).symm)
  · simp

theorem genericTay_exists_coordinates {p : ℕ} [Fact p.Prime] {k K : Type*} [Field k] [CharP k p]
    [Field K] (j : K →+* k) {h e : ℕ} {β : Type*} [DecidableEq β] {b : β → K}
    (a : β → MvPowerSeries (Fin h ⊕ Fin e) k) (ha0 : ∀ i, constantCoeff (a i) = j (b i))
    (hder : ∀ T : Finset β, ∃ L : T → (MvPowerSeries (Fin h ⊕ Fin e) k →+ k),
      (∀ t f g, L t (f * g) = constantCoeff f * L t g + constantCoeff g * L t f) ∧
      (∀ t m, L t (X (Sum.inl m)) = 0) ∧ ∀ t t' : T, L t (a t') = if t' = t then 1 else 0) :
    ∃ (s : Set β) (_ : Fintype s) (e' : ℕ)
      (Γ : MvPowerSeries (Fin h ⊕ (s ⊕ Fin e')) k ≃+* MvPowerSeries (Fin h ⊕ Fin e) k),
      Nonempty ((Fin h ⊕ (s ⊕ Fin e')) ≃ (Fin h ⊕ Fin e)) ∧
      (IsPIndependent p fun i : {i // i ∉ s} => j (b i)) ∧
      (∀ m, Γ (X (Sum.inl m)) = X (Sum.inl m)) ∧
      (∀ f, constantCoeff (Γ f) = constantCoeff f) ∧
      ∀ θ : MvPowerSeries (Fin h) K →+* MvPowerSeries (Fin h ⊕ (s ⊕ Fin e')) k,
        IsTayMap p j b s θ → ∀ i, Γ (θ (C (b i))) = a i := by
  have hp := (Fact.out : p.Prime)
  have hmemI : ∀ f : MvPowerSeries (Fin h ⊕ Fin e) k, constantCoeff f = 0 → f ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin h ⊕ Fin e) k) := fun f hf => by
    rw [← seriesMaximalIdeal_eq, mem_seriesMaximalIdeal]
    exact hf
  have : IsAdicComplete (IsLocalRing.maximalIdeal (MvPowerSeries (Fin h ⊕ Fin e) k)) (MvPowerSeries (Fin h ⊕ Fin e) k) := Descent.genericPsi_isAdicComplete
  obtain ⟨B₀, -, hB₀, hmax⟩ := genericTay_exists_maximal (p := p) (fun i => j (b i)) ∅
    (isPIndependent_of_isEmpty hp.ne_zero _)
  obtain ⟨i₂, hi₂c, hi₂⟩ := genericTay_exists_coefficientField j b B₀ hB₀ a ha0
  let s : Set β := B₀ᶜ
  let u : s → MvPowerSeries (Fin h ⊕ Fin e) k := fun i => a i - i₂ (j (b i))
  have hv := genericTay_linearIndependent j b B₀ hmax a ha0 i₂ hi₂c hi₂ hder
  have : Finite s := hv.finite
  let : Fintype s := Fintype.ofFinite s
  obtain ⟨e', w, hvw, hcard⟩ := genericTay_exists_complement hv
  rw [Module.finrank_fin_fun] at hcard
  let ν := Fin h ⊕ (s ⊕ Fin e')
  let y : ν → MvPowerSeries (Fin h ⊕ Fin e) k := Sum.elim (fun m => X (Sum.inl m))
    (Sum.elim (fun i => u i) (fun l => ∑ k', C (w l k') * X (Sum.inr k')))
  have hy : ∀ n, y n ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin h ⊕ Fin e) k) := by
    rintro (m | i | l)
    · exact hmemI _ (constantCoeff_X _)
    · exact hmemI _ (by simp [y, u, ha0, hi₂c])
    · exact hmemI _ (by simp [y, map_sum, constantCoeff_X])
  obtain ⟨Γ₀, ⟨hΓC, hΓX, hΓm⟩, -⟩ := substitution_existsUnique i₂ (IsLocalRing.maximalIdeal (MvPowerSeries (Fin h ⊕ Fin e) k)) y hy
  have hΓm1 : ∀ g : MvPowerSeries ν k, constantCoeff g = 0 → constantCoeff (Γ₀ g) = 0 := by
    intro g hg
    have h1 := hΓm 1
    rw [pow_one, pow_one] at h1
    have h2 := h1 (Ideal.mem_map_of_mem Γ₀ (mem_seriesMaximalIdeal.2 hg))
    rwa [← seriesMaximalIdeal_eq, mem_seriesMaximalIdeal] at h2
  have hΓC' : ∀ c, Γ₀ (C c) = i₂ c := fun c => by rw [← hΓC]; rfl
  have hΓcc : ∀ g, constantCoeff (Γ₀ g) = constantCoeff g := by
    intro g
    have e1 : g = C (constantCoeff g) + (g - C (constantCoeff g)) := by ring
    conv_lhs => rw [e1]
    rw [map_add, map_add, hΓC', hi₂c,
      hΓm1 _ (by rw [map_sub, constantCoeff_C, sub_self]), add_zero]
  have hcardν : Fintype.card ν = Fintype.card (Fin h ⊕ Fin e) := by
    simp only [ν, Fintype.card_sum, Fintype.card_fin]
    rw [← hcard]
  let E : ν ≃ Fin h ⊕ Fin e := Fintype.equivOfCardEq hcardν
  let Ψ : MvPowerSeries (Fin h ⊕ Fin e) k →+* MvPowerSeries (Fin h ⊕ Fin e) k :=
    Γ₀.comp (RingHomClass.toRingHom (renameEquiv k E.symm))
  have hren : ∀ g, (renameEquiv k E.symm) g = rename E.symm g := fun g => rfl
  have hΨ : Function.Bijective Ψ := by
    refine substitution_bijective_of_linearIndependent Ψ (fun g hg => ?_) ?_ ?_
    · rw [mem_seriesMaximalIdeal] at hg ⊢
      show constantCoeff (Γ₀ ((renameEquiv k E.symm) g)) = 0
      rw [hΓcc, hren, constantCoeff_rename, hg]
    · have : (fun c : k => constantCoeff (Ψ (C c))) = id := by
        funext c
        show constantCoeff (Γ₀ ((renameEquiv k E.symm) (C c))) = c
        rw [hΓcc, hren, rename_C, constantCoeff_C]
      rw [this]
      exact Function.bijective_id
    · have hX : ∀ w', Ψ (X w') = y (E.symm w') := fun w' => by
        show Γ₀ ((renameEquiv k E.symm) (X w')) = _
        rw [hren, rename_X, hΓX]
      have hfam : (fun w' => linearPart (Ψ (X w'))) = (fun n => linearPart (y n)) ∘ E.symm :=
        funext fun w' => by rw [Function.comp_apply, hX]
      rw [hfam]
      refine LinearIndependent.comp ?_ E.symm E.symm.injective
      classical
      let π : ((Fin h ⊕ Fin e) → k) →ₗ[k] (Fin e → k) := LinearMap.funLeft k k Sum.inr
      let f₁ : Fin h → ((Fin h ⊕ Fin e) → k) := fun m => linearPart (X (Sum.inl m) : MvPowerSeries _ k)
      let f₂ : s ⊕ Fin e' → ((Fin h ⊕ Fin e) → k) := fun n => linearPart (y (Sum.inr n))
      have hsplit : (fun n : ν => linearPart (y n)) = Sum.elim f₁ f₂ := by
        funext n
        rcases n with m | n <;> rfl
      rw [hsplit]
      have hπ₂ : ∀ n, π (f₂ n) = Sum.elim (fun (i : s) (k' : Fin e) =>
          coeff (Finsupp.single (Sum.inr k') 1) (a i - i₂ (j (b i)))) w n := by
        rintro (i | l)
        · rfl
        · funext k'
          exact genericTay_coeff_sum_C_mul_X (w l) Sum.inr Sum.inr_injective k'
      have hf₂ : LinearIndependent k f₂ := by
        refine LinearIndependent.of_comp π ?_
        have : π ∘ f₂ = Sum.elim (fun (i : s) (k' : Fin e) =>
            coeff (Finsupp.single (Sum.inr k') 1) (a i - i₂ (j (b i)))) w := funext hπ₂
        rw [this]
        exact hvw
      have hf₁ : LinearIndependent k f₁ := by
        have : f₁ = (Pi.basisFun k (Fin h ⊕ Fin e)) ∘ Sum.inl := by
          funext m
          simp [f₁, linearPart_X, Pi.basisFun_apply]
        rw [this]
        exact (Pi.basisFun k (Fin h ⊕ Fin e)).linearIndependent.comp Sum.inl Sum.inl_injective
      refine hf₁.sum_type hf₂ ?_
      rw [Submodule.disjoint_def]
      intro x hx₁ hx₂
      have hle : Submodule.span k (Set.range f₁) ≤ LinearMap.ker π := by
        rw [Submodule.span_le]
        rintro _ ⟨m, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker]
        funext k'
        simp [π, f₁, linearPart_X, LinearMap.funLeft_apply]
      have hπx : π x = 0 := hle hx₁
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hx₂
      rw [map_sum] at hπx
      simp only [map_smul, hπ₂] at hπx
      have hc := Fintype.linearIndependent_iff.1 hvw c hπx
      simp [hc]
  have hΓbij : Function.Bijective Γ₀ := by
    have : ⇑Γ₀ = Ψ ∘ (renameEquiv k E) := by
      funext g
      have key : (renameEquiv k E.symm) ((renameEquiv k E) g) = g := by
        rw [← renameEquiv_symm]
        exact AlgEquiv.symm_apply_apply _ _
      show Γ₀ g = Γ₀ ((renameEquiv k E.symm) ((renameEquiv k E) g))
      rw [key]
    rw [this]
    exact hΨ.comp (renameEquiv k E).bijective
  refine ⟨s, inferInstance, e', RingEquiv.ofBijective Γ₀ hΓbij, ⟨E⟩, ?_, fun m => ?_, fun f => ?_,
    fun θ hθ i => ?_⟩
  · let eq : B₀ ≃ {i // i ∉ s} := Equiv.subtypeEquivRight fun i => by simp [s]
    exact (IsPIndependent.comp_equiv_iff eq).1 hB₀
  · exact hΓX (Sum.inl m)
  · exact hΓcc f
  · obtain ⟨T, hT, hθC⟩ := hθ.exists_taylor
    show Γ₀ (θ (C (b i))) = a i
    rw [hθC]
    by_cases hi : i ∈ s
    · rw [hT.apply_of_mem i hi, map_add, map_C, map_X, map_add, hΓC', hΓX]
      simp [y, u]
    · rw [hT.apply_of_not_mem i hi, map_C, hΓC']
      exact hi₂ i (by simpa [s] using hi)

end Excellent

end LargeCharacteristic

end
