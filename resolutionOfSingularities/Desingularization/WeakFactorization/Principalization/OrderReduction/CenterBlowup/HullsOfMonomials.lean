import Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.LocalMonomialHulls
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDomination
import Desingularization.SemistableReduction.LogChartAlgebra.GaussNormValuationBound
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization.MonomialTowers Desingularization.WeakFactorization.MonomialTowers.InvariantRounds Desingularization.SemistableReduction.BirationalAlgebra

universe u

theorem mul_mem_spanIn {k K : Type u} [Field k] [Field K] [Algebra k K] {z : Subalgebra k K} {S : Set K} {c x : K}
    (hc : c ∈ z) (hx : x ∈ _root_.Desingularization.LogRegularModels.spanIn z S) : c * x ∈ _root_.Desingularization.LogRegularModels.spanIn z S := by
  have hx' : x ∈ Submodule.span z S := hx
  have h := Submodule.smul_mem _ (⟨c, hc⟩ : z) hx'
  rw [Subalgebra.smul_def, smul_eq_mul] at h
  exact h

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (F : Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs.BirationalAlgebraFacts k)
variable {K : Type u} [Field K] [Algebra k K]
include F

theorem monomialHull_eq_monomial (hMH : MonomialHullEq k) {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hS : SncSpace X π) {R : Subalgebra k K}
    (hR : R ∈ X) (P : LogMonomialPresentation π II R) (hM : Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (monomialHull π II) R) :
    ∃ μ, monomialHull π II R = _root_.Desingularization.LogRegularModels.spanIn R {monomial P.coordinates μ} ∧ ∀ b ∈ P.initialSize ∪ ⋃ j, P.size j, μ ≤ b := by
  classical
  have hE := Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs.isEssentiallyFiniteType_of_mem
    F.normal_variety hS.is_variety hR
  have hH := hMH K X π II R P hS hR
  obtain ⟨g, hg⟩ := hM
  have hmemH : ∀ b ∈ P.initialSize ∪ ⋃ j, P.size j, monomial P.coordinates b ∈ monomialHull π II R := by
    intro b hb
    rw [hH]
    exact Submodule.subset_span ⟨b, hb, rfl⟩
  have hmemg : ∀ b ∈ P.initialSize ∪ ⋃ j, P.size j, ∃ s : R, s • g = monomial P.coordinates b := by
    intro b hb
    have h := hmemH b hb
    rw [hg] at h
    exact Submodule.mem_span_singleton.mp h
  have key : ∃ b ∈ P.initialSize ∪ ⋃ j, P.size j, ∃ s : R, s • g = monomial P.coordinates b ∧
      _root_.Desingularization.LogRegularModels.IsUnitIn R (s : K) := by
    by_contra hcon
    push Not at hcon
    have hmaxl := P.coordinates.maxl
    have hNU0 : (0 : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
      rw [hmaxl]; exact Submodule.zero_mem _
    have hNUadd : ∀ x y : K, x ∈ _root_.Desingularization.LogRegularModels.nonUnits R →
        y ∈ _root_.Desingularization.LogRegularModels.nonUnits R →
        x + y ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
      intro x y hx hy
      rw [hmaxl] at hx hy ⊢
      exact Submodule.add_mem _ hx hy
    have hNUmul : ∀ a x : K, a ∈ R → x ∈ _root_.Desingularization.LogRegularModels.nonUnits R →
        a * x ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
      intro a x ha hx
      rw [hmaxl] at hx ⊢
      exact mul_mem_spanIn ha hx
    have hind : ∀ x ∈ Submodule.span R (monomial P.coordinates '' (P.initialSize ∪ ⋃ j, P.size j)),
        ∃ n ∈ _root_.Desingularization.LogRegularModels.nonUnits R, x = n * g := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨b, hb, rfl⟩ := hy
        obtain ⟨s, hs⟩ := hmemg b hb
        exact ⟨s, ⟨s.2, hcon b hb s hs⟩, by rw [← hs, Subalgebra.smul_def, smul_eq_mul]⟩
      | zero => exact ⟨0, hNU0, by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨n1, h1, rfl⟩ := hx
        obtain ⟨n2, h2, rfl⟩ := hy
        exact ⟨n1 + n2, hNUadd _ _ h1 h2, by ring⟩
      | smul a x _ hx =>
        obtain ⟨n, hn, rfl⟩ := hx
        exact ⟨a * n, hNUmul _ _ a.2 hn, by rw [Subalgebra.smul_def, smul_eq_mul]; ring⟩
    have hgH : g ∈ monomialHull π II R := by
      rw [hg]; exact Submodule.subset_span rfl
    rw [hH] at hgH
    obtain ⟨n, hn, hgn⟩ := hind g hgH
    obtain ⟨b0, hb0⟩ := P.nondegenerate
    have hg0 : g ≠ 0 := by
      intro h0
      obtain ⟨s, hs⟩ := hmemg b0 hb0
      rw [h0, smul_zero] at hs
      exact monomial_ne_zero P.coordinates b0 hs.symm
    have hn1 : n = 1 := mul_right_cancel₀ hg0 (by rw [one_mul]; exact hgn.symm)
    rw [hn1] at hn
    exact hn.2 ⟨one_mem R, one_ne_zero, by rw [inv_one]; exact one_mem R⟩
  obtain ⟨b, hb, s, hs, hu⟩ := key
  have hsu : IsUnit s := by
    exact isUnit_iff_exists_inv.mpr ⟨⟨(s : K)⁻¹, hu.2.2⟩, Subtype.ext (by simp [mul_inv_cancel₀ hu.2.1])⟩
  have hspan : _root_.Desingularization.LogRegularModels.spanIn R {monomial P.coordinates b} = monomialHull π II R := by
    rw [hg, ← hs]
    show ((Submodule.span R {s • g} : Submodule R K) : Set K) = ((Submodule.span R {g} : Submodule R K) : Set K)
    rw [Submodule.span_singleton_smul_eq hsu]
  refine ⟨b, hspan.symm, ?_⟩
  intro b' hb'
  have h := hmemH b' hb'
  rw [← hspan] at h
  exact exponent_le_of_monomial_mem_spanIn F.subalgebra_spectrum F.snc_log_coordinates P.coordinates hE P.snc h

theorem eq_monomialHull_of_isUnitIn {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hS : SncSpace X π) (hII : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X II) {R z : Subalgebra k K}
    (hR : R ∈ X) (hz : z ∈ X) (hRz : R ≤ z) (C : _root_.Desingularization.LogRegularModels.LogCoordinates R (π R)) (hC : SncCoordinates C) {μ : Fin C.r → ℕ}
    (hμ : monomialHull π II R = _root_.Desingularization.LogRegularModels.spanIn R {monomial C μ}) {f : K} (hf : monomial C μ * f ∈ II R) (hfu : _root_.Desingularization.LogRegularModels.IsUnitIn z f) :
    II z = monomialHull π II z := by
  have hm : monomial C μ ∈ _root_.Desingularization.LogRegularModels.monomials π z :=
    Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.mem_monomials_of_le
      F.coherent_ideals hS.is_variety hS.is_ideal hR hz hRz
      (Desingularization.WeakFactorization.MonomialTowers.TowerComposition.logMonomial_mem_monomials hS hR C hC μ)
  have hgen := F.coherent_ideals.gen hS.is_variety hII hR hz hRz
  have hIR : II R ⊆ _root_.Desingularization.LogRegularModels.spanIn R {monomial C μ} :=
    hμ ▸ subset_monomialHull π II R
  have hIz : II z = _root_.Desingularization.LogRegularModels.spanIn z {monomial C μ} := by
    rw [hgen]
    apply Set.Subset.antisymm
    · intro x hx
      have hx' : x ∈ Submodule.span z (II R) := hx
      show x ∈ Submodule.span z {monomial C μ}
      refine (Submodule.span_le.mpr ?_) hx'
      intro y hy
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hIR hy)
      rw [← ha]
      exact Submodule.mem_span_singleton.mpr ⟨⟨a, hRz a.2⟩, by simp [Subalgebra.smul_def]⟩
    · intro x hx
      have hx' : x ∈ Submodule.span z {monomial C μ} := hx
      show x ∈ Submodule.span z (II R)
      refine (Submodule.span_le.mpr ?_) hx'
      rintro y rfl
      have h1 : monomial C μ * f ∈ _root_.Desingularization.LogRegularModels.spanIn z (II R) :=
        Submodule.subset_span hf
      have h2 := mul_mem_spanIn hfu.2.2 h1
      have h3 : f⁻¹ * (monomial C μ * f) = monomial C μ := by field_simp [hfu.2.1]
      rw [h3] at h2
      exact h2
  apply Set.Subset.antisymm
  · exact subset_monomialHull π II z
  · have h := monomialHull_subset hm (le_of_eq hIz)
    rw [← hIz] at h
    exact h

theorem closureIdeal_eq_spanIn {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hS : SncSpace X π) {R z : Subalgebra k K} (hR : R ∈ X) (hz : z ∈ X)
    (hRz : R ≤ z) (C : _root_.Desingularization.LogRegularModels.LogCoordinates R (π R)) (hC : SncCoordinates C) (T : Finset (Fin (C.r + C.c)))
    (hT : ∀ s ∈ T, ((Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.parameterCoords C hC s : R) : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits z)
    (hdim : ∀ [IsLocalRing z], ringKrullDim z ≤ T.card) :
    Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal z R = _root_.Desingularization.LogRegularModels.spanIn R (((↑) : R → K) '' (Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.parameterCoords C hC '' (T : Set _))) ∧
      ∀ [IsLocalRing z], ringKrullDim z = T.card := by
  classical
  have hB := F.subalgebra_spectrum
  have hunit : ∀ {Z : Subalgebra k K} (a : Z),
      IsUnit a ↔ _root_.Desingularization.LogRegularModels.IsUnitIn Z (a : K) := by
    intro Z a
    constructor
    · rintro ⟨u, rfl⟩
      have h1 : ((u.1 : Z) : K) * ((u.2 : Z) : K) = 1 := by
        have h2 := congrArg (fun x : Z => (x : K)) u.3
        simp only [Subalgebra.coe_mul, Subalgebra.coe_one] at h2
        exact h2
      exact ⟨u.1.2, left_ne_zero_of_mul_eq_one h1, by rw [inv_eq_of_mul_eq_one_right h1]; exact u.2.2⟩
    · intro h
      exact isUnit_iff_exists_inv.mpr ⟨⟨(a : K)⁻¹, h.2.2⟩, Subtype.ext (by simp [mul_inv_cancel₀ h.2.1])⟩
  have hloc : ∀ {Z : Subalgebra k K}, IsLocalSubalgebra Z → IsLocalRing Z := by
    intro Z hZ
    refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self (fun a => ?_)
    rcases hZ a a.2 with h | h
    · exact Or.inl ((hunit a).mpr h)
    · exact Or.inr ((hunit (1 - a)).mpr (by simpa using h))
  have hER := Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs.isEssentiallyFiniteType_of_mem
    F.normal_variety hS.is_variety hR
  have hEz := Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs.isEssentiallyFiniteType_of_mem
    F.normal_variety hS.is_variety hz
  have hRloc := Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.isLocalSubalgebra_of_isEssentiallyFiniteType hB hER
  have hzloc := Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.isLocalSubalgebra_of_isEssentiallyFiniteType hB hEz
  have hzspec : z ∈ _root_.Desingularization.LogRegularModels.spec R :=
    Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialIdeals.mem_spec_of_le_of_mem_spec
      hB F.normal_variety hS.is_variety
      (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_self hRloc) hR hz hRz
  let A : Finset (Fin C.r) := Finset.univ.filter (fun i => Fin.castAdd C.c i ∈ T)
  let B : Finset (Fin C.c) := Finset.univ.filter (fun l => Fin.natAdd C.r l ∈ T)
  have hTAB : T = Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.faceIndices A B := by
    ext s
    refine Fin.addCases (fun i => ?_) (fun l => ?_) s
    · rw [Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.castAdd_mem_faceIndices_iff]
      simp [A]
    · rw [Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.natAdd_mem_faceIndices_iff]
      simp [B]
  have himg : ((↑) : R → K) '' (Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.parameterCoords C hC '' (T : Set _)) =
      (fun i => ((C.e i : Kˣ) : K)) '' (A : Set (Fin C.r)) ∪ C.y '' (B : Set (Fin C.c)) := by
    rw [hTAB]
    exact Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.image_parameterCoords_faceIndices C hC A B
  have hcard : T.card = A.card + B.card := by
    rw [hTAB]
    exact Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.card_faceIndices A B
  obtain ⟨ξ, hξ, hcl, -, -, htr⟩ := F.snc_log_coordinates.face C hER hC A B
  have hRξ : R ≤ ξ := Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves.le_of_mem_spec hB hξ
  have hgens : (fun i => ((C.e i : Kˣ) : K)) '' (A : Set (Fin C.r)) ∪ C.y '' (B : Set (Fin C.c)) ⊆
      _root_.Desingularization.LogRegularModels.nonUnits z := by
    rw [← himg]
    rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    exact hT s hs
  have hsub : _root_.Desingularization.LogRegularModels.spanIn R
      ((fun i => ((C.e i : Kˣ) : K)) '' (A : Set (Fin C.r)) ∪ C.y '' (B : Set (Fin C.c))) ⊆
      _root_.Desingularization.LogRegularModels.nonUnits z :=
    (Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.spanIn_subset_nonUnits_iff hB hzloc hRz).mpr hgens
  have hzξ : z ≤ ξ :=
    Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.le_of_forall_mem_nonUnits hB hzspec hξ
      (fun x hxR hxξ => by
        have hx : x ∈ Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξ R :=
          (Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.mem_closureIdeal_iff hRξ).mpr ⟨hxR, hxξ⟩
        rw [hcl] at hx
        exact hsub hx)
  have hξz : ξ ∈ _root_.Desingularization.LogRegularModels.spec z :=
    Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_of_le_of_le hξ hRz hzξ
  let _ : Algebra z ξ := (Subalgebra.inclusion hzξ).toRingHom.toAlgebra
  obtain ⟨p, hp, hpmem, -, hpl⟩ :=
    Desingularization.SemistableReduction.BirationalAlgebra.Localizations.exists_isLocalizationAtPrime_of_mem_spec hzξ hξz
  have : IsLocalRing ξ := IsLocalization.AtPrime.isLocalRing ξ p
  have : IsLocalRing z := hloc hzloc
  have hptz : IsPoint z := by
    obtain ⟨⟨s, -, -, hsA, hXeq⟩, -⟩ := hS.is_variety
    have hz' : z ∈ ⋃ A0 ∈ s, _root_.Desingularization.LogRegularModels.spec A0 := hXeq ▸ hz
    simp only [Set.mem_iUnion] at hz'
    obtain ⟨A0, hA0, hzA0⟩ := hz'
    exact ⟨A0, hsA A0 hA0, hzA0⟩
  have hptξ : IsPoint ξ := by
    obtain ⟨A0, hA0, hzA0⟩ := hptz
    exact ⟨A0, hA0, Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_trans hzA0 hξz⟩
  have htrK : Algebra.trdeg k K = ↑(C.r + C.c + C.d) := C.dim
  obtain ⟨h1, d1, hdim1, htr1, hsum1⟩ := F.dimension_formula K ξ (C.r + C.c + C.d) hptξ htrK
  let ρ : ξ →ₐ[k] IsLocalRing.ResidueField ξ := IsScalarTower.toAlgHom k ξ (IsLocalRing.ResidueField ξ)
  have hρ : Desingularization.SemistableReduction.SingularLocusIdeals.IsResidueMap ξ ρ := by
    have hρa : ∀ f : ξ, ρ f = IsLocalRing.residue ξ f := by
      intro f
      simp [ρ, IsLocalRing.ResidueField.algebraMap_eq]
    refine ⟨fun y => ?_, fun f => ?_⟩
    · obtain ⟨x, hx⟩ := IsLocalRing.residue_surjective y
      exact ⟨x, by rw [hρa, hx]⟩
    · rw [hρa, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hunit]
  have htr2 := htr (IsLocalRing.ResidueField ξ) ρ hρ
  have hh : h1 = A.card + B.card := by
    apply Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.eq_of_natCast_add_eq_natCast_add
      (N := C.r + C.c + C.d) (x := Algebra.trdeg k (IsLocalRing.ResidueField ξ))
    · rw [htr1, ← Nat.cast_add, hsum1]
    · rw [← htrK]
      exact htr2
  have hdimξ : ringKrullDim ξ = (T.card : WithBot ℕ∞) := by
    rw [hdim1, hh, hcard]
  have hht : (p.height : WithBot ℕ∞) = (T.card : WithBot ℕ∞) := by
    rw [← IsLocalization.AtPrime.ringKrullDim_eq_height p ξ, hdimξ]
  have hdz : ringKrullDim z ≤ (T.card : WithBot ℕ∞) := hdim
  have hle : (p.height : WithBot ℕ∞) ≤ ringKrullDim z := Ideal.height_le_ringKrullDim_of_ne_top hp.ne_top
  have heq : (p.height : WithBot ℕ∞) = ringKrullDim z :=
    le_antisymm hle (calc ringKrullDim z ≤ (T.card : WithBot ℕ∞) := hdz
      _ = p.height := hht.symm)
  have : FiniteRingKrullDim z := by
    refine finiteRingKrullDim_iff_ne_bot_and_top.mpr ⟨ne_bot_of_le_ne_bot WithBot.coe_ne_bot hle, fun htop => ?_⟩
    rw [htop] at hdz
    have h4 : ((T.card : ℕ) : WithBot ℕ∞) = ⊤ := top_le_iff.mp hdz
    have h5 : ((T.card : ℕ) : WithBot ℕ∞) = (((T.card : ℕ) : ℕ∞) : WithBot ℕ∞) := rfl
    rw [h5] at h4
    exact ENat.natCast_ne_top _ (WithBot.coe_eq_top.mp h4)
  have hmax : p.IsMaximal := Ideal.isMaximal_of_height_eq_ringKrullDim heq
  have hpm : p = IsLocalRing.maximalIdeal z := IsLocalRing.eq_maximalIdeal hmax
  have hξz' : ξ ≤ z :=
    Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties.le_of_forall_mem_nonUnits hB hξ hzspec
      (fun x hxR hxz => by
        have hxp : (⟨x, hRz hxR⟩ : z) ∈ p := by
          rw [hpm, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hunit]
          exact hxz.2
        exact ⟨hRξ hxR, (hpmem _).mp hxp⟩)
  have hξeq : ξ = z := le_antisymm hξz' hzξ
  subst hξeq
  refine ⟨?_, ?_⟩
  · rw [hcl, himg]
  · intro _
    exact hdimξ

end Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup
