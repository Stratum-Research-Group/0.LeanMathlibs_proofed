import LargeCharacteristic.Stage.PhaseOneCentreIdeals
import LargeCharacteristic.Stage.Points

noncomputable section

universe u

open scoped ENNReal

namespace LargeCharacteristic

section Fibre

variable {R : Type u} [CommRing R] {r : ℕ} (st : AffineStage R r)

def trivialFibre_reduction (p : Ideal R) : st.algebra →+* Laurent (R ⧸ p) r :=
  (AddMonoidAlgebra.mapRingHom (Fin r → ℤ) (Ideal.Quotient.mk p)).comp
    st.algebra.val.toRingHom

theorem trivialFibre_mem_ker (p : Ideal R) (x : st.algebra) :
    x ∈ RingHom.ker (trivialFibre_reduction st p) ↔ ∀ l, (x : Laurent R r).coeff l ∈ p := by
  rw [RingHom.mem_ker]
  constructor
  · intro h l
    have h' := congrArg (fun z : Laurent (R ⧸ p) r => z.coeff l) h
    simp only [trivialFibre_reduction, RingHom.comp_apply, AddMonoidAlgebra.coeff_mapRingHom]
      at h'
    exact Ideal.Quotient.eq_zero_iff_mem.1 (by simpa using h')
  · intro h
    rw [← AddMonoidAlgebra.coeff_inj]
    ext l
    simp only [trivialFibre_reduction, RingHom.comp_apply, AddMonoidAlgebra.coeff_mapRingHom]
    simpa using Ideal.Quotient.eq_zero_iff_mem.2 (h l)

theorem trivialFibre_coeff_algebraMap (a : R) (l : Fin r → ℤ) :
    ((algebraMap R st.algebra a : st.algebra) : Laurent R r).coeff l = if l = 0 then a else 0 := by
  classical
  show (algebraMap R (Laurent R r) a).coeff l = _
  rw [Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.one_def,
    AddMonoidAlgebra.coeff_single]
  by_cases h : l = 0
  · subst h; simp
  · simp [h]

theorem trivialFibre_algebraMap_mul_monomial (c : R) (l : Fin r → ℤ) (b : R) :
    algebraMap R (Laurent R r) c * Laurent.monomial l b = Laurent.monomial l (c * b) := by
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Laurent.monomial,
    Laurent.monomial, AddMonoidAlgebra.smul_single, smul_eq_mul]

theorem trivialFibre_monomial_mem {l : Fin r → ℤ} {c : R} (hc : c ∈ st.J l) :
    Laurent.monomial l c ∈ st.algebra := by
  classical
  intro m
  simp only [Laurent.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with h
  · subst h; exact hc
  · exact Ideal.zero_mem _

def trivialFibre_primeMap (p : PrimeSpectrum R) : PrimeSpectrum st.algebra :=
  ⟨RingHom.ker (trivialFibre_reduction st p.asIdeal), RingHom.ker_isPrime _⟩

theorem trivialFibre_primeMap_strictMono : StrictMono (trivialFibre_primeMap st) := by
  intro p p' hpp'
  rw [← PrimeSpectrum.asIdeal_lt_asIdeal] at hpp' ⊢
  obtain ⟨hle, b, hb', hb⟩ := SetLike.lt_iff_le_and_exists.1 hpp'
  refine SetLike.lt_iff_le_and_exists.2 ⟨fun x hx => ?_, algebraMap R st.algebra b, ?_, ?_⟩
  · exact (trivialFibre_mem_ker st _ x).2 fun l => hle ((trivialFibre_mem_ker st _ x).1 hx l)
  · show _ ∈ RingHom.ker _
    rw [trivialFibre_mem_ker]
    intro l
    rw [trivialFibre_coeff_algebraMap]
    split_ifs
    · exact hb'
    · exact Ideal.zero_mem _
  · show ¬ _ ∈ RingHom.ker _
    rw [trivialFibre_mem_ker]
    intro h
    apply hb
    simpa [trivialFibre_coeff_algebraMap] using h 0

theorem trivialFibre_mem_of_coeff_mem (n : Ideal st.algebra) [n.IsPrime]
    (hJ : ∀ l, ¬ st.J l ≤ n.comap (algebraMap R st.algebra)) (x : st.algebra)
    (hx : ∀ l, (x : Laurent R r).coeff l ∈ n.comap (algebraMap R st.algebra)) : x ∈ n := by
  rw [gradedSub_eq_sum_component st.algebra_isGraded x]
  refine Ideal.sum_mem _ fun l _ => ?_
  obtain ⟨c, hcJ, hcy⟩ := Set.not_subset.1 (hJ l)
  have key : algebraMap R st.algebra c *
      (⟨Laurent.component (x : Laurent R r) l, st.algebra_isGraded x x.2 l⟩ : st.algebra) =
      algebraMap R st.algebra ((x : Laurent R r).coeff l) *
        ⟨Laurent.monomial l c, trivialFibre_monomial_mem st hcJ⟩ := by
    apply Subtype.ext
    show algebraMap R (Laurent R r) c * Laurent.component (x : Laurent R r) l =
      algebraMap R (Laurent R r) ((x : Laurent R r).coeff l) * Laurent.monomial l c
    rw [Laurent.component, trivialFibre_algebraMap_mul_monomial,
      trivialFibre_algebraMap_mul_monomial, mul_comm]
  have hmem : algebraMap R st.algebra c *
      (⟨Laurent.component (x : Laurent R r) l, st.algebra_isGraded x x.2 l⟩ : st.algebra) ∈ n := by
    rw [key]
    exact Ideal.mul_mem_right _ _ (hx l)
  exact (Ideal.IsPrime.mem_or_mem ‹_› hmem).resolve_left hcy

theorem trivialFibre_maximalIdeal_le (n : Ideal st.algebra) [n.IsPrime] (hn : IsHomogeneousIdealOf n)
    (hJ : ∀ l, ¬ st.J l ≤ n.comap (algebraMap R st.algebra)) :
    IsLocalRing.maximalIdeal (Localization.AtPrime n) ≤
      (n.comap (algebraMap R st.algebra)).map
        ((algebraMap st.algebra (Localization.AtPrime n)).comp (algebraMap R st.algebra)) := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
  intro x hx
  rw [gradedSub_eq_sum_component st.algebra_isGraded x]
  refine Ideal.sum_mem _ fun l _ => ?_
  have hcomp := hn x hx l (st.algebra_isGraded x x.2 l)
  set b := (x : Laurent R r).coeff l with hb
  have hby : b ∈ n.comap (algebraMap R st.algebra) := by
    obtain ⟨c, hcJ, hcy⟩ := Set.not_subset.1 (hJ (-l))
    have key : (⟨Laurent.monomial (-l) c, trivialFibre_monomial_mem st hcJ⟩ : st.algebra) *
        ⟨Laurent.component (x : Laurent R r) l, st.algebra_isGraded x x.2 l⟩ =
        algebraMap R st.algebra (c * b) := by
      apply Subtype.ext
      show Laurent.monomial (-l) c * Laurent.monomial l b = algebraMap R (Laurent R r) (c * b)
      rw [Laurent.monomial, Laurent.monomial, AddMonoidAlgebra.single_mul_single, neg_add_cancel,
        Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def, AddMonoidAlgebra.smul_single,
        smul_eq_mul, mul_one]
    have hmem : algebraMap R st.algebra (c * b) ∈ n := by
      rw [← key]
      exact Ideal.mul_mem_left _ _ hcomp
    exact (Ideal.IsPrime.mem_or_mem (Ideal.comap_isPrime _ _) hmem).resolve_left hcy
  obtain ⟨d, hdJ, hdy⟩ := Set.not_subset.1 (hJ l)
  have key : algebraMap R st.algebra d *
      (⟨Laurent.component (x : Laurent R r) l, st.algebra_isGraded x x.2 l⟩ : st.algebra) =
      algebraMap R st.algebra b * ⟨Laurent.monomial l d, trivialFibre_monomial_mem st hdJ⟩ := by
    apply Subtype.ext
    show algebraMap R (Laurent R r) d * Laurent.component (x : Laurent R r) l =
      algebraMap R (Laurent R r) b * Laurent.monomial l d
    rw [Laurent.component, trivialFibre_algebraMap_mul_monomial,
      trivialFibre_algebraMap_mul_monomial, mul_comm]
  have hunit : IsUnit (algebraMap st.algebra (Localization.AtPrime n) (algebraMap R st.algebra d)) :=
    IsLocalization.map_units (Localization.AtPrime n) (⟨algebraMap R st.algebra d, hdy⟩ : n.primeCompl)
  rw [Ideal.mem_comap]
  refine (Ideal.unit_mul_mem_iff_mem _ hunit).1 ?_
  rw [← map_mul, key, map_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hby)

theorem trivialFibre_height_le (n : Ideal st.algebra) [n.IsPrime]
    (hJ : ∀ l, ¬ st.J l ≤ n.comap (algebraMap R st.algebra)) :
    (n.comap (algebraMap R st.algebra)).height ≤ n.height := by
  have h1 := PrimeSpectrum.height_eq_orderHeight
    (⟨n.comap (algebraMap R st.algebra), inferInstance⟩ : PrimeSpectrum R)
  have h2 := PrimeSpectrum.height_eq_orderHeight (⟨n, inferInstance⟩ : PrimeSpectrum st.algebra)
  rw [h1, h2]
  refine (Order.height_le_height_apply_of_strictMono _ (trivialFibre_primeMap_strictMono st) _).trans
    (Order.height_mono ?_)
  rw [← PrimeSpectrum.asIdeal_le_asIdeal]
  intro x hx
  exact trivialFibre_mem_of_coeff_mem st n hJ x ((trivialFibre_mem_ker st _ x).1 hx)

theorem trivialFibre_isRegularLocalRing [IsNoetherianRing R] (hS1 : st.S1) (n : Ideal st.algebra)
    [n.IsPrime] (hn : IsHomogeneousIdealOf n)
    (hJ : ∀ l, ¬ st.J l ≤ n.comap (algebraMap R st.algebra))
    (hreg : IsRegularLocalRing (Localization.AtPrime (n.comap (algebraMap R st.algebra)))) :
    IsRegularLocalRing (Localization.AtPrime n) := by
  set y := n.comap (algebraMap R st.algebra) with hy
  have := phaseOneSigma_isNoetherianRing st hS1
  have : IsNoetherianRing (Localization.AtPrime n) :=
    IsLocalization.isNoetherianRing n.primeCompl _ inferInstance
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  let ψ := Localization.localRingHom y n (algebraMap R st.algebra) rfl
  have hψ : ∀ b : R, ψ (algebraMap R (Localization.AtPrime y) b) =
      algebraMap st.algebra (Localization.AtPrime n) (algebraMap R st.algebra b) :=
    fun b => Localization.localRingHom_to_map _ _ _ _ _
  have heq : IsLocalRing.maximalIdeal (Localization.AtPrime n) =
      (IsLocalRing.maximalIdeal (Localization.AtPrime y)).map ψ := by
    apply le_antisymm
    · refine (trivialFibre_maximalIdeal_le st n hn hJ).trans ?_
      rw [Ideal.map_le_iff_le_comap]
      intro b hb
      rw [Ideal.mem_comap, RingHom.comp_apply, ← hψ]
      refine Ideal.mem_map_of_mem _ ?_
      rw [IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime y) y]
      exact hb
    · rw [Ideal.map_le_iff_le_comap]
      intro z hz
      rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      exact mem_nonunits_iff.1 ((IsLocalRing.mem_maximalIdeal _).1 hz) (isUnit_of_map_unit ψ z hu)
  set M := IsLocalRing.maximalIdeal (Localization.AtPrime y) with hM
  have hfg : Submodule.FG M := IsNoetherian.noetherian M
  have hgen := hfg.finite_generators
  have hspan : M.map ψ = Ideal.span (ψ '' M.generators) := by
    have hsg : Ideal.span (M.generators) = M := M.span_generators
    conv_lhs => rw [← hsg]
    rw [Ideal.map_span]
  have hle : (IsLocalRing.maximalIdeal (Localization.AtPrime n)).spanFinrank ≤ M.spanFinrank := by
    rw [heq, hspan, ← Submodule.FG.generators_ncard hfg]
    exact (Submodule.spanFinrank_span_le_ncard_of_finite (hgen.image _)).trans
      (Set.ncard_image_le hgen)
  calc ((IsLocalRing.maximalIdeal (Localization.AtPrime n)).spanFinrank : WithBot ℕ∞)
      ≤ (M.spanFinrank : WithBot ℕ∞) := by exact_mod_cast hle
    _ = ringKrullDim (Localization.AtPrime y) := hreg.spanFinrank_maximalIdeal
    _ = y.height := IsLocalization.AtPrime.ringKrullDim_eq_height y _
    _ ≤ n.height := by exact_mod_cast trivialFibre_height_le st n hJ
    _ = ringKrullDim (Localization.AtPrime n) :=
      (IsLocalization.AtPrime.ringKrullDim_eq_height n _).symm

end Fibre

section Centre

variable {k : Type u} [Field k] {d : ℕ} (I : StageInvariant k d)
variable {R : Type u} [CommRing R] [Algebra k R] {r : ℕ} (st : AffineStage R r)
variable (io₀ : Lex (ℕᵒᵈ × ℝ≥0∞)) (ep₀ : Fin r → ℝ)

theorem trivialFibre_centreIdeal_not_le [IsNoetherianRing R] [Algebra.FiniteType k R]
    (hS1 : st.S1) (hS5 : st.S5)
    (heft : ∀ (q : Ideal st.algebra) [q.IsPrime], st.IsPoint q →
      EFTLocal k d (Localization.AtPrime q))
    (hle : ∀ (q : Ideal st.algebra) (hq : q.IsPrime), st.IsPoint q → io₀ ≤ st.ioAt I q hq)
    (hmu : 1 < ioMu io₀) (Z : Set (Ideal R))
    (hS4 : st.S4 Z) (hZ : ∀ x ∈ Z, ∀ y : Ideal R, y.IsPrime → y ≤ x → y ∈ Z)
    (hreg : ∀ x ∈ Z, ∃ _ : x.IsPrime, IsRegularLocalRing (Localization.AtPrime x)) {a : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1) :
    ∀ x ∈ Z, ¬ (st.phaseOneCentreIdeal I io₀ ep₀ a).comap (algebraMap R st.algebra) ≤ x := by
  classical
  intro x hx
  obtain ⟨hxp, -⟩ := hreg x hx
  have := phaseOneSigma_isNoetherianRing st hS1
  set s := st.phaseOneSigmaIdeal I io₀ ep₀ with hs
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing st.algebra s
  obtain ⟨hmin, -⟩ := phaseOneSigma_minimalPrimes_sigma I st io₀ ep₀ hS1 hS5 heft hle
  have hex : ∀ n, n ∈ s.minimalPrimes → ∃ b : R, b ∉ x ∧ ∃ K : ℕ, ∀ _ : n.IsPrime,
      algebraMap st.algebra (Localization.AtPrime n) (algebraMap R st.algebra (b ^ K)) ∈
        I.ideal (Localization.AtPrime n) a := by
    intro n hn
    have : n.IsPrime := hn.1.1
    obtain ⟨hq, hnpt, hnio, -⟩ := hmin hn
    have hnot : ¬ n.comap (algebraMap R st.algebra) ≤ x := by
      intro hyx
      have hyZ := hZ x hx _ inferInstance hyx
      obtain ⟨_, hRy⟩ := hreg _ hyZ
      have hOn := trivialFibre_isRegularLocalRing st hS1 n hnpt.2.1 (hS4 _ hyZ) hRy
      have hE := heft n hnpt
      have h1 : I.mu (Localization.AtPrime n) = 1 := (I.reg _ hE).2 hOn
      have h2 : ioMu io₀ = I.mu (Localization.AtPrime n) := by
        rw [← hnio]
        rfl
      omega
    obtain ⟨b, hbn, hbx⟩ := Set.not_subset.1 hnot
    obtain ⟨K, hK⟩ :=
      phaseOneSigma_pow_mem_of_minimal I st io₀ ep₀ hS1 hS5 heft hle ha ha' n hn _ hbn
    exact ⟨b, hbx, K, fun _ => by rw [map_pow]; exact hK⟩
  choose! b hb K hK using hex
  set u := ∏ n ∈ hfin.toFinset, b n ^ K n with hu
  have hux : u ∉ x := by
    have := hxp
    intro hmem
    obtain ⟨n, hnF, hn'⟩ := Ideal.IsPrime.prod_mem_iff.1 hmem
    exact hb n (hfin.mem_toFinset.1 hnF) (hxp.mem_of_pow_mem _ hn')
  have huC : algebraMap R st.algebra u ∈ st.phaseOneCentreIdeal I io₀ ep₀ a := by
    rw [phaseOneSigma_mem_centreIdeal_iff I st io₀ ep₀ hS1 hS5 heft hle]
    intro n _ hn
    rw [hu, ← Finset.mul_prod_erase _ _ (hfin.mem_toFinset.2 hn), map_mul, map_mul]
    exact Ideal.mul_mem_right _ _ (hK n hn ‹_›)
  exact fun hle' => hux (hle' huC)

end Centre

end LargeCharacteristic

end
