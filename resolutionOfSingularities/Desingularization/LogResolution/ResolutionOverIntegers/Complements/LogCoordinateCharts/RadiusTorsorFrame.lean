import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionComapBase
import Mathlib.FieldTheory.RatFunc.IntermediateField
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.RadiusTorsorTower
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem mem_spanIn_singleton {L : Subalgebra k K} {x g : K} : x ∈ spanIn L {g} ↔ ∃ c ∈ L, x = c * g := by
  change x ∈ Submodule.span L {g} ↔ _
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨⟨c, hc⟩, rfl⟩

theorem unitIdeal_eq_spanIn_one (R : Subalgebra k K) : unitIdeal R = spanIn R {1} := by
  ext x
  rw [mem_spanIn_singleton]
  constructor
  · intro h
    exact ⟨x, h, (mul_one x).symm⟩
  · rintro ⟨c, hc, rfl⟩
    rw [mul_one]
    exact hc

variable [FaithfulSMul k K]

theorem isOpenSubspace_self (hV : VarietyProperties k) {W : PointSpace k K} (hW : IsNormalVariety W) : IsOpenSubspace W W :=
  ⟨subset_rfl, fun _ hR => hV.pt hW hR⟩

theorem radiusTorsorHypotheses_of_isPrincipalAt (hI : IdealSheafProperties k) (hV : VarietyProperties k) {j : ℕ} (F : EquivariantBoundaryVariety k K j) (hP : ∀ R ∈ F.X, IsPrincipalAt F.π R) :
    Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.RadiusTorsorHypotheses F F.X F.π unitIdeal := by
  have hop := isOpenSubspace_self hV F.var
  refine ⟨F.idl, (hI.ops F.idl F.idl).2.2.2.2, F.πinv, (hI.ops_inv F.idl F.πinv F.πinv).2.2.2.2,
    fun R hR => (hI.at_pt hop F.idl hR).1, fun R hR => ?_⟩
  obtain ⟨hsub, -, T, -, ⟨f, hfT, hf0⟩, hT⟩ := hI.at_pt hop F.idl hR
  have hpull : pullback F.X F.π R = F.π R := hI.pull_self F.var F.idl hR
  obtain ⟨g, hg⟩ := hP R hR
  have hgmem : g ∈ F.π R := by
    rw [hg]
    exact Submodule.subset_span rfl
  refine ⟨⟨g, ⟨hsub hgmem, ?_, ?_⟩, hg⟩, ⟨1, ⟨R.one_mem, one_ne_zero, ?_⟩, unitIdeal_eq_spanIn_one R⟩⟩
  · rintro rfl
    have hf : f ∈ F.π R := by
      rw [hT]
      exact Submodule.subset_span hfT
    rw [hg, mem_spanIn_singleton] at hf
    obtain ⟨c, -, hc⟩ := hf
    exact hf0 (by rw [hc, mul_zero])
  · rw [hpull]
    intro x hx
    exact ⟨hsub hx, 1, by rw [pow_one, ← hg]; exact hx⟩
  · rw [hpull]
    intro x hx
    refine ⟨hsub hx, 1, ?_⟩
    rw [pow_one, ← unitIdeal_eq_spanIn_one]
    exact hsub hx

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem exists_radiusTorsorFrame_of_isPrincipalAt (hI : IdealSheafProperties k) (hM : ModelProperties k) (hB : ChartAxioms k) (hV : VarietyProperties k) (hR : ExistsRadiusTorsorFrame k) {j : ℕ}
    (F : EquivariantBoundaryVariety k K j) (hP : ∀ R ∈ F.X, IsPrincipalAt F.π R) {r : ℕ} (hr : 0 < r) :
    ∃ F' : EquivariantBoundaryVariety k (RatFunc K) (j + 1), IsRadiusTorsorFrame F F.X F.π unitIdeal r (RatFunc.X : RatFunc K) F' ∧
      ∀ R' ∈ F'.X, IsPrincipalAt F'.π R' := by
  have h := radiusTorsorHypotheses_of_isPrincipalAt hI hV F hP
  obtain ⟨F', hX, hπ, hp, hg, hT, hu, -, -⟩ := hR K j F F.X F.X F.π unitIdeal r (hM.self F).1 (isOpenSubspace_self hV F.var)
    ⟨⊤, hV.top F.var⟩ F.inv hr h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2 (RatFunc K) RatFunc.X
    RatFunc.transcendental_X RatFunc.adjoin_X
  refine ⟨F', ⟨RatFunc.transcendental_X, RatFunc.adjoin_X, hX, hπ, hp, hg, hT,
    fun A m₁ m₂ hd => (hu A m₁ m₂ hd).1⟩, ?_⟩
  intro R' hR'
  have hR'2 := hR'
  rw [hX] at hR'2
  obtain ⟨A, m₁, m₂, hd, hRA⟩ := hR'2
  obtain ⟨-, -, hAX, -, -, -, -, hgen⟩ := hd
  have : FaithfulSMul k (RatFunc K) := CubeExtension.faithfulSMul_extensionField (K := K)
  have hloc : IsLocalSubalgebra R' := (hB.spec_iff.1 hRA).1
  have hle : mapToExtensionField (K' := RatFunc K) A ≤ R' := by
    refine le_trans ?_ (CubeExtension.le_of_mem_spec hRA)
    refine le_trans ?_ (CubeExtension.le_normalization _)
    exact fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hS : ∀ R ∈ spec A, pullback F.X F.π R = spanIn R {m₁} := fun R hRs => by
    rw [hI.pull_self F.var F.idl (hAX hRs)]
    exact (hgen R hRs).1
  refine ⟨algebraMap K (RatFunc K) m₁, ?_⟩
  rw [hπ R' hR', ExtensionFieldIdeal.pullToExtension_eq_spanIn_image hB hV F.var hAX hS hloc hle, Set.image_singleton]

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem normalizedBlowup_boundaryIdeal_isNormalVariety_and (hM : ModelProperties k) (F : EquivariantBoundaryVariety k K 0) :
    IsNormalVariety (normalizedBlowup F.X F.π) ∧ F.G.IsCoveredByHomogeneousCharts (normalizedBlowup F.X F.π) ∧ IsModification (normalizedBlowup F.X F.π) F.X ∧
    F.IsAdmissibleIdeal (normalizedBlowup F.X F.π) (pullback F.X F.π) ∧ F.tube (normalizedBlowup F.X F.π) = F.tube F.X ∧
    ∀ R, (R ∈ normalizedBlowup F.X F.π ∧ (1 : K) ∈ pullback F.X F.π R) ↔ (R ∈ F.X ∧ (1 : K) ∈ F.π R) :=
  hM.var (hM.isModel_blowup (hM.self F).1 (hM.self F).2)

noncomputable def normalizedBlowupFrame (hI : IdealSheafProperties k) (hM : ModelProperties k) (F : EquivariantBoundaryVariety k K 0) : EquivariantBoundaryVariety k K 0 where
  X := normalizedBlowup F.X F.π
  G := F.G
  π := pullback F.X F.π
  var := (normalizedBlowup_boundaryIdeal_isNormalVariety_and hM F).1
  inv := (normalizedBlowup_boundaryIdeal_isNormalVariety_and hM F).2.1
  idl := (normalizedBlowup_boundaryIdeal_isNormalVariety_and hM F).2.2.2.1.1
  πinv := (normalizedBlowup_boundaryIdeal_isNormalVariety_and hM F).2.2.2.1.2.1
  reg := by
    intro R hR h1
    obtain ⟨hRX, h1'⟩ := ((normalizedBlowup_boundaryIdeal_isNormalVariety_and hM F).2.2.2.2.2 R).1 ⟨hR, h1⟩
    have e := hI.pull_self F.var F.idl hRX
    have g := F.reg R hRX h1'
    unfold IsLogRegular at *
    rw [e]; exact g
  p := F.p
  p_prime := F.p_prime
  p_nonunit := F.p_nonunit
  pπ := by
    intro R hR
    obtain ⟨R0, hR0, hd⟩ := (normalizedBlowup_boundaryIdeal_isNormalVariety_and hM F).2.2.1.1 R hR
    exact Submodule.subset_span ⟨R0, hR0, hd, F.pπ R0 hR0⟩
  πdeg0 := by
    intro R hR
    obtain ⟨A, hA, hAinv, hRA, hAX⟩ := (normalizedBlowup_boundaryIdeal_isNormalVariety_and hM F).2.1 R hR
    obtain ⟨S, -, hgen, hhom, -, -⟩ :=
      hI.inv_fin (normalizedBlowup_boundaryIdeal_isNormalVariety_and hM F).2.2.2.1.1 (normalizedBlowup_boundaryIdeal_isNormalVariety_and hM F).2.2.2.1.2.1 hA hAinv hAX
    refine ⟨A, hA, hAinv, hRA, hAX, S, hgen.1, fun f hf => ?_, hgen.2⟩
    obtain ⟨l, hl⟩ := hhom f hf
    rwa [Subsingleton.elim l 0] at hl

end
end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.RadiusTorsorTower
