import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormSphereGermDefs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LevelModels
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Set
universe u
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K]

theorem mem_of_mem_spanIn {R : Subalgebra Λ K} {S : Set K} (hS : S ⊆ R) {x : K} (hx : x ∈ spanIn R S) : x ∈ R := by
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hS hy
  | zero => exact R.zero_mem
  | add y z _ _ hy hz => exact R.add_mem hy hz
  | smul r y _ hy => rw [Subalgebra.smul_def, smul_eq_mul]; exact R.mul_mem r.2 hy

theorem mem_spanIn_singleton_one {R : Subalgebra Λ K} {x : K} (hx : x ∈ R) : x ∈ spanIn R {1} := by
  have := Submodule.smul_mem (Submodule.span R ({1} : Set K)) (⟨x, hx⟩ : R) (Submodule.subset_span rfl)
  rw [Subalgebra.smul_def, smul_eq_mul, mul_one] at this
  exact this

theorem subset_of_isCoherentIdeal_of_isNormalVariety {X : PointSpace Λ K} {J : IdealSheaf Λ K} (hX : IsNormalVariety X) (hJ : IsCoherentIdeal X J) {R : Subalgebra Λ K}
    (hR : R ∈ X) : J R ⊆ R := by
  obtain ⟨⟨s, -, -, hch, hXs⟩, -⟩ := hX
  have hR' := hR
  rw [hXs] at hR'
  simp only [mem_iUnion] at hR'
  obtain ⟨A, hA, hRA⟩ := hR'
  obtain ⟨S, -, hSA, -, hJS⟩ := hJ A (hch A hA) (by rw [hXs]; exact subset_biUnion_of_mem hA)
  rw [hJS R hRA]
  obtain ⟨p, -, rfl⟩ := hRA
  refine fun x hx => mem_of_mem_spanIn (fun y hy => ?_) hx
  exact Algebra.subset_adjoin (Or.inl (hSA hy))

theorem pullback_subset_self {X : PointSpace Λ K} {J : IdealSheaf Λ K} (hJ : ∀ R ∈ X, J R ⊆ R) (R : Subalgebra Λ K) :
    pullback X J R ⊆ R :=
  fun _ hx => mem_of_mem_spanIn (by rintro f ⟨R0, hR0, hdom, hf⟩; exact hdom.1 (hJ R0 hR0 hf)) hx

variable [FaithfulSMul Λ K]

theorem idealPow_zero (J : IdealSheaf Λ K) : idealPow J 0 = (unitIdeal : IdealSheaf Λ K) := by
  funext R; ext x
  simp only [idealPow, unitIdeal, pow_zero, SetLike.mem_coe, Submodule.mem_one]
  constructor
  · rintro ⟨y, rfl⟩; exact y.2
  · intro hx; exact ⟨⟨x, hx⟩, rfl⟩

variable (F : EquivariantBoundaryVariety Λ K 0)

theorem isOpenSubspace_space : IsOpenSubspace F.X F.X := by
  obtain ⟨⟨s, -, -, hch, hXs⟩, -⟩ := F.var
  refine ⟨subset_rfl, fun R hR => ?_⟩
  have hR' := hR
  rw [hXs] at hR'
  simp only [mem_iUnion] at hR'
  obtain ⟨A, hA, hRA⟩ := hR'
  exact ⟨A, hch A hA, hRA, by rw [hXs]; exact subset_biUnion_of_mem hA⟩

variable {F}
theorem exists_isCentredAt (w : NormSphere F) : ∃ R ∈ F.X, w.1.IsCentredAt R := w.2.1.2.2

variable (hP : ValuativePointProperties Λ) (hM : ModelProperties Λ)
include hM

theorem isAdmissibleIdeal_mul_add_pow {I J : IdealSheaf Λ K} (hI : F.IsAdmissibleIdeal F.X I) (hJ : F.IsAdmissibleIdeal F.X J) :
    F.IsAdmissibleIdeal F.X (idealMul I J) ∧ F.IsAdmissibleIdeal F.X (idealAdd I J) ∧ (∀ n, F.IsAdmissibleIdeal F.X (idealPow I n)) :=
  let h := hM.qops (hM.self F).1 (isOpenSubspace_space F) hI hJ
  ⟨h.1, h.2.1, h.2.2.1⟩

theorem isAdmissibleIdeal_boundaryIdeal : F.IsAdmissibleIdeal F.X F.π := (hM.self F).2

theorem isAdmissibleIdeal_unitIdeal : F.IsAdmissibleIdeal F.X (unitIdeal : IdealSheaf Λ K) := by
  rw [← idealPow_zero F.π]; exact (isAdmissibleIdeal_mul_add_pow hM (isAdmissibleIdeal_boundaryIdeal hM) (isAdmissibleIdeal_boundaryIdeal hM)).2.2 0

theorem idealNorm_pos_of_isAdmissibleIdeal {J : IdealSheaf Λ K} (hJ : F.IsAdmissibleIdeal F.X J) (w : NormSphere F) : 0 < idealNorm F.X J w.1 :=
  hM.pos (hM.self F).1 (isOpenSubspace_space F) hJ.1 hJ.2.2 w.2.1

include hP
theorem idealNorm_unitIdeal (w : NormSphere F) : idealNorm F.X (unitIdeal : IdealSheaf Λ K) w.1 = 1 := by
  obtain ⟨R, hR, hc⟩ := exists_isCentredAt w
  exact ((hP.norm_ops F.var (isAdmissibleIdeal_unitIdeal hM).1 (isAdmissibleIdeal_unitIdeal hM).1 ⟨R, hR, hc⟩).2.2.2.2.2.2 R hR hc).2
    (show (1 : K) ∈ (R : Set K) from R.one_mem)

theorem idealNorm_nonneg_and_le_one {J : IdealSheaf Λ K} (hJ : F.IsAdmissibleIdeal F.X J) (w : NormSphere F) :
    0 ≤ idealNorm F.X J w.1 ∧ idealNorm F.X J w.1 ≤ 1 :=
  let h := hP.norm_ops F.var hJ.1 hJ.1 (exists_isCentredAt w)
  ⟨h.2.2.2.2.1, h.2.2.2.2.2.1⟩

theorem idealNorm_idealMul {I J : IdealSheaf Λ K} (hI : F.IsAdmissibleIdeal F.X I) (hJ : F.IsAdmissibleIdeal F.X J) (w : NormSphere F) :
    idealNorm F.X (idealMul I J) w.1 = idealNorm F.X I w.1 * idealNorm F.X J w.1 :=
  (hP.norm_ops F.var hI.1 hJ.1 (exists_isCentredAt w)).1

theorem idealNorm_idealAdd {I J : IdealSheaf Λ K} (hI : F.IsAdmissibleIdeal F.X I) (hJ : F.IsAdmissibleIdeal F.X J) (w : NormSphere F) :
    idealNorm F.X (idealAdd I J) w.1 = max (idealNorm F.X I w.1) (idealNorm F.X J w.1) :=
  (hP.norm_ops F.var hI.1 hJ.1 (exists_isCentredAt w)).2.1

theorem idealNorm_idealPow {I : IdealSheaf Λ K} (hI : F.IsAdmissibleIdeal F.X I) (n : ℕ) (w : NormSphere F) :
    idealNorm F.X (idealPow I n) w.1 = idealNorm F.X I w.1 ^ n :=
  (hP.norm_ops F.var hI.1 hI.1 (exists_isCentredAt w)).2.2.1 n

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LevelModels
