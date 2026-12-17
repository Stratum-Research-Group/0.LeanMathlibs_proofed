import Foliation.Curves.Local.Derivations.BasisDerivationsUnique

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω}

namespace TowerChart

variable {c : TowerChart F T} (H : c.DerivationLatticeBasisHypotheses)
include H

theorem DerivationLatticeBasisHypotheses.powerSeriesEmbeddingHypotheses : c.PowerSeriesEmbeddingHypotheses := ⟨H.isStandardFramedSetup, H.monomialExpansionFacts, H.chartRingsRegularHenselisation, H.isTower, H.isChart⟩

theorem DerivationLatticeBasisHypotheses.basisDerivation_mem_R_of_mem_coordPolySubalgebraOverBase (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) {x : Ω} (hx : x ∈ c.coordPolySubalgebraOverBase) :
    ((c.basisDerivation e ⟨x, H.mem_towerTopField_of_mem_R x (H.powerSeriesEmbeddingHypotheses.coordPolySubalgebraOverBase_le_R hx)⟩ : T.stageField F T.numBlocks) : Ω) ∈ c.stageRing T.numBlocks := by
  induction hx using Algebra.adjoin_induction with
  | mem v hv =>
    rcases hv with (hv | ⟨i, rfl⟩) | ⟨p, -, rfl⟩
    · exact c.kap_subset_R T.numBlocks (H.basisDerivation_mem_kap e hv)
    · have := H.basisDerivation_apply_coord e (Sum.inl i)
      change ((c.basisDerivation e ⟨c.coord (Sum.inl i), _⟩ : T.stageField F T.numBlocks) : Ω) ∈ c.stageRing T.numBlocks
      rw [this]
      split_ifs with h1
      · subst h1; exact c.xp_mem_R i _
      · exact Subalgebra.one_mem _
      · exact Subalgebra.zero_mem _
    · have := H.basisDerivation_apply_coord e (Sum.inr (Sum.inr p))
      change ((c.basisDerivation e ⟨c.coord (Sum.inr (Sum.inr p)), _⟩ : T.stageField F T.numBlocks) : Ω) ∈ c.stageRing T.numBlocks
      rw [this]
      split_ifs with h1 h2
      · subst h1; simp at h2
      · exact Subalgebra.one_mem _
      · exact Subalgebra.zero_mem _
  | algebraMap r =>
    have : (⟨algebraMap k Ω r, H.mem_towerTopField_of_mem_R _ (H.powerSeriesEmbeddingHypotheses.coordPolySubalgebraOverBase_le_R (c.coordPolySubalgebraOverBase.algebraMap_mem r))⟩ : T.stageField F T.numBlocks) =
      algebraMap k (T.stageField F T.numBlocks) r := rfl
    rw [this, Derivation.map_algebraMap]; exact Subalgebra.zero_mem _
  | add x y hx hy ihx ihy =>
    have : (⟨x + y, H.mem_towerTopField_of_mem_R _ (H.powerSeriesEmbeddingHypotheses.coordPolySubalgebraOverBase_le_R (c.coordPolySubalgebraOverBase.add_mem hx hy))⟩ : T.stageField F T.numBlocks) =
      ⟨x, H.mem_towerTopField_of_mem_R _ (H.powerSeriesEmbeddingHypotheses.coordPolySubalgebraOverBase_le_R hx)⟩ + ⟨y, H.mem_towerTopField_of_mem_R _ (H.powerSeriesEmbeddingHypotheses.coordPolySubalgebraOverBase_le_R hy)⟩ := rfl
    rw [this, map_add]; exact Subalgebra.add_mem _ ihx ihy
  | mul x y hx hy ihx ihy =>
    have : (⟨x * y, H.mem_towerTopField_of_mem_R _ (H.powerSeriesEmbeddingHypotheses.coordPolySubalgebraOverBase_le_R (c.coordPolySubalgebraOverBase.mul_mem hx hy))⟩ : T.stageField F T.numBlocks) =
      ⟨x, H.mem_towerTopField_of_mem_R _ (H.powerSeriesEmbeddingHypotheses.coordPolySubalgebraOverBase_le_R hx)⟩ * ⟨y, H.mem_towerTopField_of_mem_R _ (H.powerSeriesEmbeddingHypotheses.coordPolySubalgebraOverBase_le_R hy)⟩ := rfl
    rw [this, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    push_cast
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ (H.powerSeriesEmbeddingHypotheses.coordPolySubalgebraOverBase_le_R hx) ihy)
      (Subalgebra.mul_mem _ (H.powerSeriesEmbeddingHypotheses.coordPolySubalgebraOverBase_le_R hy) ihx)

omit H in

noncomputable def evalToCoordPolySubalgebraOverBase (c : TowerChart F T) : MvPolynomial (RegularParameterIndex F T) c.residueField →+* c.coordPolySubalgebraOverBase where
  toFun Q := ⟨MvPolynomial.aeval c.coords Q, c.aeval_coords_mem_coordPolySubalgebraOverBase Q⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a b)
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ a b)

omit H in
theorem evalRingHom_coordPolySubalgebraOverBase_bijective (hind : AlgebraicIndependent c.residueField c.coords) : Function.Bijective (evalToCoordPolySubalgebraOverBase c) := by
  constructor
  · intro a b hab
    exact (algebraicIndependent_iff_injective_aeval.1 hind) (congrArg Subtype.val hab)
  · intro s
    have hs : (s : Ω) ∈ c.coordPolySubalgebra := c.mem_coordPolySubalgebra_of_mem_coordPolySubalgebraOverBase s.2
    change (s : Ω) ∈ Algebra.adjoin c.residueField (Set.range c.coords) at hs
    rw [Algebra.adjoin_range_eq_range_aeval] at hs
    obtain ⟨Q, hQ⟩ := hs
    exact ⟨Q, Subtype.ext hQ⟩

set_option synthInstance.maxHeartbeats 400000 in
theorem DerivationLatticeBasisHypotheses.isIntegrallyClosed_coordPolySubalgebraOverBase : IsIntegrallyClosed c.coordPolySubalgebraOverBase := by
  haveI : IsIntegrallyClosed (MvPolynomial (RegularParameterIndex F T) c.residueField) := inferInstance
  exact IsIntegrallyClosed.of_equiv (RingEquiv.ofBijective _ (evalRingHom_coordPolySubalgebraOverBase_bijective H.powerSeriesEmbeddingHypotheses.coords_algebraicIndependent))

theorem DerivationLatticeBasisHypotheses.henselizationIn_coordPolySubalgebraOverBase_eq_R : henselizationIn k (c.coordPolySubalgebraOverBase : Set Ω) = c.stageRing T.numBlocks := by
  rw [henselizationIn_adjoin]
  exact (c.R_eq_henselizationIn H.isStandardFramedSetup H.hensInUnionAbsorbs H.isChart T.numBlocks le_rfl).symm

theorem DerivationLatticeBasisHypotheses.basisDerivation_mem_R (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) (s : T.stageField F T.numBlocks) (hs : (s : Ω) ∈ c.stageRing T.numBlocks) :
    ((c.basisDerivation e s : T.stageField F T.numBlocks) : Ω) ∈ c.stageRing T.numBlocks := by
  haveI := H.isIntegrallyClosed_coordPolySubalgebraOverBase
  have hS1 : ∀ x ∈ c.coordPolySubalgebraOverBase, ‖x‖ ≤ 1 := fun x hx =>
    (R_subset_normLeOneIn H.chartRingsRegularHenselisation H.isTower H.isChart le_rfl (H.powerSeriesEmbeddingHypotheses.coordPolySubalgebraOverBase_le_R hx)).2
  have key := H.derivationPreservesHensIn H.isStandardFramedSetup.1 c.coordPolySubalgebraOverBase hS1 this (T.stageField F T.numBlocks) (c.basisDerivation e)
    (by rw [H.henselizationIn_coordPolySubalgebraOverBase_eq_R]; exact fun v hv => H.mem_towerTopField_of_mem_R v hv)
    (fun s' hs' => by rw [H.henselizationIn_coordPolySubalgebraOverBase_eq_R]; exact H.basisDerivation_mem_R_of_mem_coordPolySubalgebraOverBase e hs')
  rw [H.henselizationIn_coordPolySubalgebraOverBase_eq_R] at key
  exact key s hs

theorem DerivationLatticeBasisHypotheses.basisDerivation_mem_Lam (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) : c.basisDerivation e ∈ c.logDerivations := by
  refine ⟨H.basisDerivation_mem_R e, fun i s hs => ?_⟩
  have : s = ⟨c.coord (Sum.inl i), H.coord_mem _⟩ := Subtype.ext hs
  rw [this, H.basisDerivation_apply_coord e (Sum.inl i)]
  split_ifs with h1
  · exact ⟨1, Subalgebra.one_mem _, by subst h1; simp [coord]⟩
  · exact ⟨1, Subalgebra.one_mem _, by subst h1; simp at *⟩
  · exact ⟨0, Subalgebra.zero_mem _, by simp⟩

end TowerChart

end Foliation.Curves.Local.Derivations
