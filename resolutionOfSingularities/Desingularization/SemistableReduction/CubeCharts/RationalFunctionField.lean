import Desingularization.SemistableReduction.PolydiscInvariance.CubeCellDecomposition
open scoped BigOperators
namespace Desingularization.SemistableReduction.CubeTranslations.ExistsCubeModel
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
noncomputable section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] (σ : Type)

abbrev RationalFunctionField (K : Type u) [Field K] (σ : Type) : Type u := FractionRing (MvPolynomial σ K)

def constantsEmbedding : K →ₐ[k] RationalFunctionField K σ := IsScalarTower.toAlgHom k K (RationalFunctionField K σ)

def indeterminate (a : σ) : RationalFunctionField K σ := algebraMap (MvPolynomial σ K) (RationalFunctionField K σ) (MvPolynomial.X a)

theorem constantsEmbedding_apply (x : K) : (constantsEmbedding (k := k) (K := K) σ x : RationalFunctionField K σ) = algebraMap (MvPolynomial σ K) (RationalFunctionField K σ) (MvPolynomial.C x) := by
  simp [constantsEmbedding, IsScalarTower.algebraMap_apply K (MvPolynomial σ K) (RationalFunctionField K σ)]

theorem algebraicIndependent_indeterminate : AlgebraicIndependent (constantsEmbedding (k := k) (K := K) σ).fieldRange (indeterminate (K := K) σ) := by
  have H : AlgebraicIndependent K (indeterminate (K := K) σ) := (MvPolynomial.algebraicIndependent_X σ K).map'
    (f := IsScalarTower.toAlgHom K (MvPolynomial σ K) (RationalFunctionField K σ))
    (IsFractionRing.injective (MvPolynomial σ K) (RationalFunctionField K σ))
  let φ : K →+* (constantsEmbedding (k := k) (K := K) σ).fieldRange :=
    (constantsEmbedding (k := k) (K := K) σ).toRingHom.codRestrict (constantsEmbedding (k := k) (K := K) σ).fieldRange (fun x => ⟨x, rfl⟩)
  have hφ : Function.Bijective φ := by
    refine ⟨fun x y hxy => (constantsEmbedding (k := k) (K := K) σ).toRingHom.injective (congrArg Subtype.val hxy), ?_⟩
    rintro ⟨y, x, rfl⟩; exact ⟨x, rfl⟩
  let ψ := RingEquiv.ofBijective φ hφ
  refine H.of_ringHom_of_comp_eq (g := RingHom.id _) ψ.symm ψ.symm.injective ?_
  ext y
  obtain ⟨x, rfl⟩ := ψ.surjective y
  simp only [RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply, RingEquiv.symm_apply_apply]
  rfl

theorem algebraMap_mem_adjoin_constantsEmbedding_indeterminate (p : MvPolynomial σ K) : algebraMap (MvPolynomial σ K) (RationalFunctionField K σ) p ∈
    IntermediateField.adjoin k (Set.range (constantsEmbedding (k := k) (K := K) σ) ∪ Set.range (indeterminate (K := K) σ)) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [← constantsEmbedding_apply (k := k)]; exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨a, rfl⟩)
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p a hp => rw [map_mul]; exact mul_mem hp (IntermediateField.subset_adjoin _ _ (Or.inr ⟨a, rfl⟩))

theorem adjoin_constantsEmbedding_indeterminate_eq_top : IntermediateField.adjoin k (Set.range (constantsEmbedding (k := k) (K := K) σ) ∪ Set.range (indeterminate (K := K) σ)) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ K) y
  exact div_mem (algebraMap_mem_adjoin_constantsEmbedding_indeterminate σ a) (algebraMap_mem_adjoin_constantsEmbedding_indeterminate σ b)

section
variable {σ} {L : Type u} [Field L] [Algebra k L] (j : K →ₐ[k] L) (w : σ → L)

theorem eval₂Hom_injective_of_algebraicIndependent (hw : AlgebraicIndependent j.fieldRange w) :
    Function.Injective (MvPolynomial.eval₂Hom (j : K →+* L) w) := by
  let φ : K →+* j.fieldRange := j.toRingHom.codRestrict j.fieldRange (fun x => ⟨x, rfl⟩)
  have hφ : Function.Injective φ := fun x y hxy => j.toRingHom.injective (congrArg Subtype.val hxy)
  intro p q hpq
  have key : ∀ r : MvPolynomial σ K, MvPolynomial.eval₂Hom (j : K →+* L) w r =
      MvPolynomial.aeval w (MvPolynomial.map φ r) := by
    intro r
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    rfl
  rw [key, key] at hpq
  exact MvPolynomial.map_injective φ hφ (hw hpq)

variable (hw : AlgebraicIndependent j.fieldRange w)

def liftRingHom : RationalFunctionField K σ →+* L :=
  IsFractionRing.lift (A := MvPolynomial σ K) (eval₂Hom_injective_of_algebraicIndependent j w hw)

theorem liftRingHom_algebraMap (p : MvPolynomial σ K) :
    liftRingHom j w hw (algebraMap (MvPolynomial σ K) (RationalFunctionField K σ) p) = MvPolynomial.eval₂Hom (j : K →+* L) w p :=
  IsFractionRing.lift_algebraMap _ _

def liftAlgHom : RationalFunctionField K σ →ₐ[k] L :=
  { liftRingHom j w hw with
    commutes' := fun c => by
      have : algebraMap k (RationalFunctionField K σ) c = algebraMap (MvPolynomial σ K) (RationalFunctionField K σ) (MvPolynomial.C (algebraMap k K c)) := by
        rw [← constantsEmbedding_apply (k := k)]; simp [constantsEmbedding]
      simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe, MonoidHom.coe_coe]
      rw [this, liftRingHom_algebraMap]
      simp }

theorem liftAlgHom_constantsEmbedding (x : K) : liftAlgHom j w hw (constantsEmbedding (k := k) (K := K) σ x) = j x := by
  show liftRingHom j w hw _ = _
  rw [constantsEmbedding_apply, liftRingHom_algebraMap]; simp

theorem liftAlgHom_indeterminate (a : σ) : liftAlgHom j w hw (indeterminate σ a) = w a := by
  show liftRingHom j w hw _ = _
  rw [indeterminate, liftRingHom_algebraMap]; simp

end
end
end Desingularization.SemistableReduction.CubeTranslations.ExistsCubeModel
