import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.DominationAndSpanIn
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
namespace NormalizedBlowupModels
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

noncomputable def idealGermsInField (I : S.IdealSheafData) (x : S) : Set K :=
  ⋃ U : S.affineOpens, ⋃ h : x ∈ (U : S.Opens),
    (fun a => M.φ ((stalkToFunctionField x).hom ((S.presheaf.germ (U : S.Opens) x h).hom a))) '' (I.ideal U : Set Γ(S, U))

theorem idealGermsInField_subset (I : S.IdealSheafData) (x : S) : idealGermsInField M I x ⊆ M.stalkSubalgebra x := by
  intro f hf
  simp only [idealGermsInField, Set.mem_iUnion, Set.mem_image] at hf
  obtain ⟨U, hU, a, _, rfl⟩ := hf
  exact Algebra.subset_adjoin ⟨_, rfl⟩

theorem eq_of_stalkSubalgebra_eq (hPL : ModelPointIsLocal k) (hDU : ModelPointDominatedUnique k) {x y : S} (h : M.stalkSubalgebra x = M.stalkSubalgebra y) : x = y :=
  hDU K S M (M.stalkSubalgebra x) x y (hPL K S M x) (dominates_refl _) (by rw [← h]; exact dominates_refl _)

theorem idealOfSheaf_stalkSubalgebra_eq_spanIn (hinj : ∀ x y : S, M.stalkSubalgebra x = M.stalkSubalgebra y → x = y) (I : S.IdealSheafData) (x : S) :
    M.idealOfSheaf I (M.stalkSubalgebra x) = spanIn (M.stalkSubalgebra x) (idealGermsInField M I x) := by
  ext f
  constructor
  · rintro ⟨y, hy, hf⟩
    obtain rfl := hinj _ _ hy
    exact hf
  · intro hf
    exact ⟨x, rfl, hf⟩

theorem one_mem_idealOfSheaf_of_not_mem_support {I : S.IdealSheafData} {x : S} (hx : x ∉ I.support) :
    (1 : K) ∈ M.idealOfSheaf I (M.stalkSubalgebra x) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hz : x ∉ S.zeroLocus (U := U) (I.ideal ⟨U, hU⟩) := fun h =>
    hx ((I.mem_support_iff_of_mem (U := ⟨U, hU⟩) hxU).mpr h)
  rw [Scheme.zeroLocus_def] at hz
  simp only [Set.mem_iInter, not_forall] at hz
  obtain ⟨a, ha, hxa⟩ := hz
  have hu : IsUnit ((S.presheaf.germ U x hxU).hom a) :=
    (S.mem_basicOpen a x hxU).mp (by simpa using hxa)
  refine ⟨x, rfl, ?_⟩
  show (1 : K) ∈ spanIn (M.stalkSubalgebra x) (idealGermsInField M I x)
  have hg : M.φ ((stalkToFunctionField x).hom ((S.presheaf.germ U x hxU).hom a)) ∈ idealGermsInField M I x :=
    Set.mem_iUnion.mpr ⟨⟨U, hU⟩, Set.mem_iUnion.mpr ⟨hxU, ⟨a, ha, rfl⟩⟩⟩
  have hinv : M.φ ((stalkToFunctionField x).hom (↑hu.unit⁻¹)) ∈ M.stalkSubalgebra x := Algebra.subset_adjoin ⟨_, rfl⟩
  have e : (1 : K) = (⟨_, hinv⟩ : M.stalkSubalgebra x) • M.φ ((stalkToFunctionField x).hom ((S.presheaf.germ U x hxU).hom a)) := by
    rw [Subalgebra.smul_def, smul_eq_mul]
    rw [← map_mul, ← map_mul, hu.val_inv_mul, map_one, map_one]
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hg)

theorem pullback_eq_spanIn_of_dominates (hDU : ModelPointDominatedUnique k) {O : Subalgebra k K} (hO : O ∈ spec O) {x : S}
    (hd : Dominates O (M.stalkSubalgebra x)) (J : IdealSheaf k K) : pullback M.space J O = spanIn O (J (M.stalkSubalgebra x)) := by
  have h : {f | ∃ R ∈ M.space, Dominates O R ∧ f ∈ J R} = J (M.stalkSubalgebra x) := by
    ext f
    constructor
    · rintro ⟨R, ⟨y, rfl⟩, hy, hf⟩
      obtain rfl := hDU K S M O y x hO hy hd
      exact hf
    · intro hf
      exact ⟨_, ⟨x, rfl⟩, hd, hf⟩
  show spanIn O {f | ∃ R ∈ M.space, Dominates O R ∧ f ∈ J R} = _
  rw [h]

theorem isPrincipalAt_pullback_of_dominates (hDU : ModelPointDominatedUnique k) (hPL : ModelPointIsLocal k) {S₁ S₂ : Scheme.{u}} [IsIntegral S₁]
    [IsIntegral S₂] (M₁ : FunctionFieldModel S₁ k K) (M₂ : FunctionFieldModel S₂ k K) (J : IdealSheaf k K) {x : S} {x₁ : S₁} {x₂ : S₂}
    (h1 : Dominates (M₁.stalkSubalgebra x₁) (M.stalkSubalgebra x)) (h2 : Dominates (M₂.stalkSubalgebra x₂) (M₁.stalkSubalgebra x₁))
    (hp : IsPrincipalAt (pullback M.space J) (M₁.stalkSubalgebra x₁)) : IsPrincipalAt (pullback M.space J) (M₂.stalkSubalgebra x₂) := by
  obtain ⟨g, hg⟩ := hp
  refine ⟨g, ?_⟩
  rw [pullback_eq_spanIn_of_dominates M hDU (hPL K S₂ M₂ x₂) (dominates_trans h1 h2)]
  rw [pullback_eq_spanIn_of_dominates M hDU (hPL K S₁ M₁ x₁) h1] at hg
  rw [← spanIn_spanIn_of_le h2.1 (J (M.stalkSubalgebra x)), hg, spanIn_spanIn_of_le h2.1]

theorem one_mem_idealOfSheaf_of_one_mem_pullback (hDU : ModelPointDominatedUnique k) (hPL : ModelPointIsLocal k) {S₂ : Scheme.{u}} [IsIntegral S₂]
    (M₂ : FunctionFieldModel S₂ k K) (I : S.IdealSheafData) {x : S} {x₂ : S₂} (hd : Dominates (M₂.stalkSubalgebra x₂) (M.stalkSubalgebra x))
    (h1 : (1 : K) ∈ pullback M.space (M.idealOfSheaf I) (M₂.stalkSubalgebra x₂)) : (1 : K) ∈ M.idealOfSheaf I (M.stalkSubalgebra x) := by
  have hinj : ∀ a b : S, M.stalkSubalgebra a = M.stalkSubalgebra b → a = b := fun a b h => eq_of_stalkSubalgebra_eq M hPL hDU h
  rw [pullback_eq_spanIn_of_dominates M hDU (hPL K S₂ M₂ x₂) hd, idealOfSheaf_stalkSubalgebra_eq_spanIn M hinj] at h1
  rw [idealOfSheaf_stalkSubalgebra_eq_spanIn M hinj]
  exact one_mem_spanIn_of_one_mem_spanIn_spanIn hd (hPL K S₂ M₂ x₂) (idealGermsInField_subset M I x) h1

theorem one_mem_pullback_of_one_mem {S₂ : Scheme.{u}} [IsIntegral S₂] (M₂ : FunctionFieldModel S₂ k K) (J : IdealSheaf k K) {x : S} {x₂ : S₂}
    (hd : Dominates (M₂.stalkSubalgebra x₂) (M.stalkSubalgebra x)) (h1 : (1 : K) ∈ J (M.stalkSubalgebra x)) : (1 : K) ∈ pullback M.space J (M₂.stalkSubalgebra x₂) :=
  Submodule.subset_span ⟨_, ⟨x, rfl⟩, hd, h1⟩

end NormalizedBlowupModels
end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
