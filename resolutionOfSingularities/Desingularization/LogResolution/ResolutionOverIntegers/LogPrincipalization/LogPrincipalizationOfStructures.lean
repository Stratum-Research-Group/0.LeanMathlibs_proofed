import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LogPrincipalizationDefs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ValuationSubalgebras
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LogCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Submodule
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isUnitIn_of_one_mem_spanIn {R : Subalgebra k K} {m : K} (hm : m ∈ R) (h : (1 : K) ∈ spanIn R {m}) : IsUnitIn R m := by
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h
  have ha' : (a : K) * m = 1 := ha
  refine ⟨hm, right_ne_zero_of_mul_eq_one ha', ?_⟩
  rw [← eq_inv_of_mul_eq_one_left ha']; exact a.2

theorem radicalIn_of_one_mem {R : Subalgebra k K} {S : Set K} (h : (1 : K) ∈ S) : radicalIn R S = (R : Set K) := by
  ext f
  refine ⟨fun hf => hf.1, fun hf => ⟨hf, 1, ?_⟩⟩
  have := Submodule.smul_mem (span R S) (⟨f, hf⟩ : R) (subset_span h : (1 : K) ∈ span R S)
  rw [pow_one]
  rwa [show (⟨f, hf⟩ : R) • (1 : K) = f from mul_one f] at this

theorem nonUnitsIn_eq_spanIn_and_ringKrullDim_of_one_mem {R : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR) (h1 : (1 : K) ∈ πR) :
    nonUnitsIn R = spanIn R (Set.range C.y) ∧ ringKrullDim R = (C.c : WithBot ℕ∞) := by
  obtain ⟨a₀, ha₀, hgen, hrad⟩ := C.bdry
  have h1R : (1 : K) ∈ radicalIn R πR := ⟨one_mem _, 1, by rw [pow_one]; exact subset_span h1⟩
  rw [hrad] at h1R
  obtain ⟨-, n, hn⟩ := h1R
  rw [one_pow] at hn
  have hu0 := isUnitIn_of_one_mem_spanIn (C.mem a₀ ha₀) hn
  have ha0 : a₀ = 0 := C.inj a₀ ha₀ 0 (zero_mem _) _ hu0 (by simp)
  have hQ : ∀ a ∈ C.Q, a = 0 := by
    intro a ha
    obtain ⟨n, hn⟩ := hgen a ha
    rw [ha0, smul_zero, zero_sub] at hn
    have hinv : ((∏ i, C.e i ^ a i : Kˣ) : K)⁻¹ ∈ R := by
      have := C.mem _ hn
      simpa [zpow_neg, Finset.prod_inv_distrib] using this
    have hu : IsUnitIn R ((∏ i, C.e i ^ a i : Kˣ) : K) := ⟨C.mem a ha, Units.ne_zero _, hinv⟩
    by_contra hne
    have : ((∏ i, C.e i ^ a i : Kˣ) : K) ∈ nonUnitsIn R := by
      rw [C.maxl]; exact subset_span (Or.inl ⟨a, ha, hne, rfl⟩)
    exact this.2 hu
  have hS : {f : K | ∃ a ∈ C.Q, a ≠ 0 ∧ f = ((∏ i, C.e i ^ a i : Kˣ) : K)} = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun f ⟨a, ha, hne, _⟩ => hne (hQ a ha)
  have hI : nonUnitMonomialIdeal R C.e C.Q = ⊥ := by
    unfold nonUnitMonomialIdeal; rw [Ideal.span_eq_bot]
    rintro x ⟨a, ha, hne, -⟩; exact absurd (hQ a ha) hne
  refine ⟨by rw [C.maxl, hS, Set.empty_union], ?_⟩
  have := C.dimq
  rw [hI, ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot R)] at this
  exact this

theorem exists_logCoordinates_of_regular_of_one_mem {R : Subalgebra k K} {πR : Set K} {c : ℕ} (y : Fin c → K) (hy : ∀ i, y i ∈ R)
    (hmax : nonUnitsIn R = spanIn R (Set.range y)) (hdim : ringKrullDim R = (c : WithBot ℕ∞)) (h1 : (1 : K) ∈ πR) :
    ∃ C : LogCoordinates R πR, ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i := by
  have hsub : ∀ a : Fin 0 → ℤ, a = 0 := fun a => funext fun i => i.elim0
  have hE : ∀ (e : Fin 0 → Kˣ) (a : Fin 0 → ℤ), ((∏ i, e i ^ a i : Kˣ) : K) = 1 := by intro e a; simp
  have hS : ∀ e : Fin 0 → Kˣ, {f : K | ∃ a ∈ (⊤ : AddSubmonoid (Fin 0 → ℤ)), a ≠ 0 ∧
      f = ((∏ i, e i ^ a i : Kˣ) : K)} = ∅ :=
    fun e => Set.eq_empty_iff_forall_notMem.2 fun f ⟨a, _, hne, _⟩ => hne (hsub a)
  have hI : ∀ e : Fin 0 → Kˣ, nonUnitMonomialIdeal R e ⊤ = ⊥ := fun e => by
    unfold nonUnitMonomialIdeal; rw [Ideal.span_eq_bot]
    rintro x ⟨a, -, hne, -⟩; exact absurd (hsub a) hne
  refine ⟨
    { r := 0
      c := c
      e := Fin.elim0
      Q := ⊤
      y := y
      fg := (AddSubmonoid.fg_iff _).2 ⟨∅, eq_top_iff.2 fun a _ => by rw [hsub a]; exact zero_mem _, Set.finite_empty⟩
      sat := fun _ _ _ _ => trivial
      gen := eq_top_iff.2 fun a _ => by rw [hsub a]; exact zero_mem _
      mem := fun a _ => by rw [hE]; exact one_mem _
      yR := hy
      maxl := by rw [hS, Set.empty_union]; exact hmax
      dimq := by rw [hI, ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot R)]; exact hdim
      dim := by rw [zero_add]; exact hdim
      mono := ?_
      inj := fun a _ b _ _ _ _ => (hsub a).trans (hsub b).symm
      bdry := ⟨0, trivial, fun _ _ => ⟨0, trivial⟩, ?_⟩ },
    fun a => ⟨fun _ i => i.elim0, fun _ => trivial⟩⟩
  · intro m hm _ hsub'
    obtain ⟨-, n, hn⟩ := hsub' h1
    rw [one_pow] at hn
    exact ⟨0, trivial, m, isUnitIn_of_one_mem_spanIn hm hn, by rw [hE, mul_one]⟩
  · rw [hE, radicalIn_of_one_mem h1, radicalIn_of_one_mem (Set.mem_singleton 1)]

variable [FaithfulSMul k K]

theorem le_normalization (A : Subalgebra k K) : A ≤ ToricExtension.normalization A := fun x hx =>
  mem_normalization.2 (isIntegral_algebraMap (R := A) (A := K) (x := ⟨x, hx⟩))

theorem exists_subset_eq_spanIn_of_isCoherentIdeal {X : PointSpace k K} (hX : IsNormalVariety X) {π : IdealSheaf k K} (hπ : IsCoherentIdeal X π) {R : Subalgebra k K}
    (hR : R ∈ X) : ∃ S : Set K, S ⊆ R ∧ π R = spanIn R S := by
  obtain ⟨⟨s, -, -, hs, hXs⟩, -⟩ := hX
  have hR' := hR
  rw [hXs] at hR'
  obtain ⟨A, hAs, hRA⟩ := Set.mem_iUnion₂.1 hR'
  obtain ⟨S, -, hSA, -, hS⟩ := hπ A (hs A hAs) (by rw [hXs]; exact Set.subset_biUnion_of_mem hAs)
  exact ⟨S, fun x hx => NormalAffineChart.le_of_mem_spec hRA (hSA hx), hS R hRA⟩

theorem isNormal_of_mem_of_isNormalVariety {X : PointSpace k K} (hX : IsNormalVariety X) {R : Subalgebra k K} (hR : R ∈ X) : IsNormal R := by
  obtain ⟨⟨s, -, -, hs, hXs⟩, -⟩ := hX
  have hR' := hR
  rw [hXs] at hR'
  obtain ⟨A, hAs, p, hp, e⟩ := Set.mem_iUnion₂.1 hR'
  intro x hx
  rw [e] at hx ⊢
  exact mem_localizationAt_of_isIntegral hp (hs A hAs).2.2 x hx

theorem isStrictNormalCrossingsPrincipal_of_one_mem_pullback {j : ℕ} (F : EquivariantBoundaryVariety k K j) {J : IdealSheaf k K} (hJ : IsCoherentIdeal F.X J)
    (hJc : IsCosupportedIn F.X J (pullback F.X F.π)) {R : Subalgebra k K} (hR : R ∈ normalizedBlowup F.X J)
    (h1 : (1 : K) ∈ pullback F.X F.π R) : IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R := by
  obtain ⟨R₁, hR₁, jj, hjj, hjj0, A, hAdef, hRA, hd₁⟩ := hR
  have hRloc : IsLocalSubalgebra R := (NormalAffineChart.mem_spec_iff.1 hRA).1
  have hπsub : ∀ R' ∈ F.X, F.π R' ⊆ R' := fun R' h => by
    obtain ⟨S, hS, e⟩ := exists_subset_eq_spanIn_of_isCoherentIdeal F.var F.idl h
    rw [e]; exact mem_of_mem_span_of_subset hS
  obtain ⟨R₀, hR₀, hd₀, f, hf, hfu⟩ : ∃ R₀ ∈ F.X, Dominates R R₀ ∧ ∃ f ∈ F.π R₀, IsUnitIn R₀ f := by
    by_contra hne
    have hsub : {f | ∃ R' ∈ F.X, Dominates R R' ∧ f ∈ F.π R'} ⊆ nonUnitsIn R := by
      rintro f ⟨R', hR', hd, hf⟩
      exact hd.2 ⟨hπsub R' hR' hf, fun hu => hne ⟨R', hR', hd, f, hf, hu⟩⟩
    have h1N : (1 : K) ∈ nonUnitsIn R := by
      rw [← NormalAffineChart.spanIn_nonUnitsIn_eq hRloc]; exact Submodule.span_mono hsub h1
    exact h1N.2 (NormalAffineChart.isUnitIn_one R)
  have h1₀ : (1 : K) ∈ F.π R₀ := by
    obtain ⟨S, -, e⟩ := exists_subset_eq_spanIn_of_isCoherentIdeal F.var F.idl hR₀
    rw [e] at hf ⊢
    have := NormalAffineChart.mul_mem_span hfu.2.2 hf
    rwa [inv_mul_cancel₀ hfu.2.1] at this
  obtain ⟨O, hO, hdO⟩ := AwayLocalization.exists_isValuationSubalgebra_dominates hRloc
  have e01 : R₀ = R₁ :=
    F.var.2 R₀ hR₀ R₁ hR₁ O hO (NormalAffineChart.dominates_trans hdO hd₀) (NormalAffineChart.dominates_trans hdO hd₁)
  subst e01
  obtain ⟨SJ, hSJ, eJ⟩ := exists_subset_eq_spanIn_of_isCoherentIdeal F.var hJ hR₀
  have hJsub : J R₀ ⊆ R₀ := by rw [eJ]; exact mem_of_mem_span_of_subset hSJ
  have h1J : (1 : K) ∈ J R₀ := by
    have hp : (1 : K) ∈ pullback F.X F.π R₀ := subset_span ⟨R₀, hR₀, NormalAffineChart.dominates_refl _, h1₀⟩
    obtain ⟨-, n, hn⟩ := hJc R₀ hR₀ hp
    rw [one_pow] at hn
    rw [eJ] at hn ⊢
    unfold spanIn at hn ⊢
    rwa [Submodule.span_eq] at hn
  have hAR : A ≤ R := NormalAffineChart.le_of_mem_spec hRA
  have hjjR : jj⁻¹ ∈ R := by
    have : (1 : K) / jj ∈ A := by
      rw [hAdef]; exact le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨1, h1J, rfl⟩))
    rw [one_div] at this; exact hAR this
  have hju : IsUnitIn R₀ jj := by
    by_contra hn
    have : jj ∈ nonUnitsIn R := hd₁.2 ⟨hJsub hjj, hn⟩
    exact this.2 ⟨hd₁.1 (hJsub hjj), hjj0, hjjR⟩
  have hB : Algebra.adjoin k ((R₀ : Set K) ∪ (fun f => f / jj) '' J R₀) ≤ R₀ := by
    rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨g, hg, rfl⟩)
    · exact hx
    · show g / jj ∈ R₀
      rw [div_eq_mul_inv]; exact mul_mem (hJsub hg) hju.2.2
  have hN := isNormal_of_mem_of_isNormalVariety F.var hR₀
  have hA : A ≤ R₀ := by
    rw [hAdef, ToricExtension.normalization, Algebra.adjoin_le_iff]
    intro x hx
    apply hN
    change IsIntegral _ x at hx
    rw [AwayLocalization.isIntegral_iff_forall_isValuationSubalgebra] at hx ⊢
    exact fun O hO hRO => hx O hO (hB.trans hRO)
  have hRle : R ≤ R₀ := by
    obtain ⟨q, hq, e⟩ := hRA
    have hbu : ∀ b : A, b ∉ q → IsUnitIn R (b : K) := fun b hb => by rw [e]; exact isUnitIn_localizationAt hb
    rw [e, localizationAt, Algebra.adjoin_le_iff]
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact hA hx
    · by_contra hn
      have : (b : K) ∈ nonUnitsIn R := hd₁.2 ⟨hA b.2, fun hu => hn hu.2.2⟩
      exact this.2 (hbu b hb)
  have eR : R = R₀ := le_antisymm hRle hd₁.1
  obtain ⟨C⟩ := F.reg R₀ hR₀ h1₀
  obtain ⟨hmax, hdim⟩ := nonUnitsIn_eq_spanIn_and_ringKrullDim_of_one_mem C h1₀
  rw [eR] at h1 ⊢
  refine ⟨exists_logCoordinates_of_regular_of_one_mem C.y C.yR hmax hdim h1, 1, ?_⟩
  rw [spanIn_one]
  ext x
  constructor
  · intro hx
    exact mem_of_mem_span_of_subset (by rintro f ⟨R', hR', hd, hf⟩; exact hd.1 (hπsub R' hR' hf)) x hx
  · intro hx
    have := NormalAffineChart.mul_mem_span hx h1
    rwa [mul_one] at this

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LogCoordinates
