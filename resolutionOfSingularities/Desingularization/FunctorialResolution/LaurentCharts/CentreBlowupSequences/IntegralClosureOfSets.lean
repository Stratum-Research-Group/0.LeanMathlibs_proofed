import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.IntegralClosureOfBlowupAlgebra
import Desingularization.FunctorialResolution.LaurentCharts.ArcsToLaurentData
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.MonomialFractionField
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.PolynomialEmbedding
import Desingularization.FunctorialResolution.LaurentCharts.TorusCoordinatesInCharts
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.IntegralClosureOfSets
universe u

section

open Polynomial

section

variable {L : Type u} [Field L]

def _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet (S : Set L) : Set L := {y | IsIntegral (Algebra.adjoin ℤ S) y}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.isIntegral_iff_exists_monic {B : Type*} [CommRing B] [Algebra B L] (R : Subalgebra B L) (y : L) :
    IsIntegral R y ↔ ∃ p : L[X], p.Monic ∧ p.eval y = 0 ∧ ∀ i, p.coeff i ∈ (R : Set L) := by
  constructor
  · intro h
    refine h.elim fun p hp => ⟨p.map (algebraMap R L), hp.1.map _, ?_, fun i => ?_⟩
    · rw [eval_map]; exact hp.2
    · rw [coeff_map]; exact (p.coeff i).2
  · intro h
    refine h.elim fun p hp => ?_
    have hl : p ∈ lifts (algebraMap R L) :=
      (lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, hp.2.2 i⟩, rfl⟩
    refine (lifts_and_natDegree_eq_and_monic hl hp.1).elim fun q hq => ⟨q, hq.2.2, ?_⟩
    rw [← eval_map, hq.1]; exact hp.2.1

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.isIntegral_congr_of_coe_eq {B B' : Type*} [CommRing B] [iB : Algebra B L] [CommRing B'] [iB' : Algebra B' L]
    (R : Subalgebra B L) (R' : Subalgebra B' L) (h : (R : Set L) = R') (y : L) :
    IsIntegral R y ↔ IsIntegral R' y := by
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.isIntegral_iff_exists_monic, _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.isIntegral_iff_exists_monic, h]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet (S : Set L) : S ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet S := fun x hx =>
  isIntegral_algebraMap (R := Algebra.adjoin ℤ S) (x := (⟨x, Algebra.subset_adjoin hx⟩ : Algebra.adjoin ℤ S))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet_subset_of_subset {S S' : Set L} (h : S ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet S') : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet S ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet S' := by
  intro y hy
  let B' := Algebra.adjoin ℤ S'
  let T : Subalgebra B' L := integralClosure B' L
  have hT : (Algebra.adjoin ℤ S : Set L) ⊆ (T : Set L) := by
    let T' : Subalgebra ℤ L := T.restrictScalars ℤ
    have : Algebra.adjoin ℤ S ≤ T' := Algebra.adjoin_le h
    exact this
  have hyT : IsIntegral T y := by
    refine (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.isIntegral_iff_exists_monic T y).2 (((_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.isIntegral_iff_exists_monic _ y).1 hy).elim fun p hp => ⟨p, hp.1, hp.2.1, fun i => hT (hp.2.2 i)⟩)
  letI aRC : Algebra B' T := T.algebra
  letI aCL : Algebra T L := T.toAlgebra
  let aRL : Algebra B' L := B'.toAlgebra
  letI : @IsScalarTower B' T L aRC.toSMul aCL.toSMul aRL.toSMul :=
    @IsScalarTower.of_algebraMap_eq B' T L B'.toCommSemiring T.toCommSemiring inferInstance
      aRC aCL aRL (fun _ => rfl)
  letI : Algebra.IsIntegral B' T := integralClosure.algebraIsIntegral
  exact isIntegral_trans (R := B') (A := T) y hyT

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet_congr {S S' : Set L} (h : S ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet S') (h' : S' ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet S) : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet S = _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet S' :=
  le_antisymm (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet_subset_of_subset h) (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet_subset_of_subset h')

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.mem_adjoin_iff_mem_adjoin_int {A : Type*} [CommRing A] [Algebra A L] (S : Set L) (x : L) :
    x ∈ Algebra.adjoin A S ↔ x ∈ Algebra.adjoin ℤ (Set.range (algebraMap A L) ∪ S) := by
  have hZ : Subring.closure (Set.range (algebraMap ℤ L) ∪ (Set.range (algebraMap A L) ∪ S)) =
      Subring.closure (Set.range (algebraMap A L) ∪ S) := by
    refine le_antisymm (Subring.closure_le.2 (Set.union_subset (fun z hz => hz.elim fun m hm => ?_)
      Subring.subset_closure)) (Subring.closure_mono Set.subset_union_right)
    rw [← hm, eq_intCast]
    exact intCast_mem _ m
  rw [Algebra.mem_adjoin_iff, Algebra.mem_adjoin_iff, hZ]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.mem_adjoin_int_iff_mem_closure {inst : Algebra ℤ L} (S : Set L) (x : L) :
    x ∈ Algebra.adjoin ℤ S ↔ x ∈ Subring.closure S := by
  have hZ : Subring.closure (Set.range (algebraMap ℤ L) ∪ S) = Subring.closure S := by
    refine le_antisymm (Subring.closure_le.2 (Set.union_subset (fun z hz => hz.elim fun m hm => ?_)
      Subring.subset_closure)) (Subring.closure_mono Set.subset_union_right)
    rw [← hm, eq_intCast]
    exact intCast_mem _ m
  rw [Algebra.mem_adjoin_iff, hZ]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.setOf_isIntegral_adjoin_int_eq {inst : Algebra ℤ L} (S : Set L) :
    {y | IsIntegral (@Algebra.adjoin ℤ L _ _ inst S) y} = _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet S :=
  Set.ext fun y => _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.isIntegral_congr_of_coe_eq (iB := inst) (iB' := Ring.toIntAlgebra L) (@Algebra.adjoin ℤ L _ _ inst S) (@Algebra.adjoin ℤ L _ _ (Ring.toIntAlgebra L) S)
    (Set.ext fun x => (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.mem_adjoin_int_iff_mem_closure (inst := inst) S x).trans (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.mem_adjoin_int_iff_mem_closure (inst := Ring.toIntAlgebra L) S x).symm) y

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.setOf_isIntegral_adjoin_eq {A : Type*} [CommRing A] [Algebra A L] (S : Set L) :
    {y | IsIntegral (Algebra.adjoin A S) y} = _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet (Set.range (algebraMap A L) ∪ S) := by
  ext y
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.isIntegral_congr_of_coe_eq _ _ (Set.ext fun x => _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.mem_adjoin_iff_mem_adjoin_int S x) y

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.coe_integralClosureOfBlowupAlgebra_eq {A : Type u} [CommRing A] [Algebra A L] (X G : Set L) (g : L) :
    ((_root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra X G g : Subalgebra A L) : Set L) =
      _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet (Set.range (algebraMap A L) ∪ (X ∪ (fun n => n * Ring.inverse g) '' G)) :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.setOf_isIntegral_adjoin_eq _

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.chartPart_integralClosureOfBlowupAlgebra {A : Type u} [CommRing A] [IsDomain A] {r : ℕ} (X : Subalgebra A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r))
    (τ : Fin r → FractionRing A) (G : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (g : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.laurentIntegralPart (_root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra (X : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) G g) τ = _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet (_root_.Desingularization.FunctorialResolution.LaurentCharts.laurentIntegralPart X τ ∪ (fun n => n * Ring.inverse g) '' G) := by
  let rA := Set.range (algebraMap A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r))
  let T := Set.range (fun D => _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (τ D))) ∪
    Set.range (fun D => _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (AddMonoidAlgebra.single (-(2 • Pi.single D 1)) (τ D)⁻¹))
  let Gg := (fun n => n * Ring.inverse g) '' G
  have hY : ∀ X' : Subalgebra A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r), _root_.Desingularization.FunctorialResolution.LaurentCharts.laurentIntegralPart X' τ = _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet (rA ∪ ((X' : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ T)) := fun X' => by
    have e : ((X' : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ Set.range (fun D => _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (τ D))) ∪
        Set.range (fun D => _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (AddMonoidAlgebra.single (-(2 • Pi.single D 1)) (τ D)⁻¹))) =
        (X' : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ T := Set.union_assoc _ _ _
    unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.laurentIntegralPart
    rw [e]
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.setOf_isIntegral_adjoin_eq _
  have hN : ((_root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra (X : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) G g : Subalgebra A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) =
      _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet (rA ∪ ((X : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ Gg)) := _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.coe_integralClosureOfBlowupAlgebra_eq _ _ _
  rw [hY, hN, hY]
  have hX : ∀ x ∈ (X : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)), x ∈ rA ∪ ((X : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ T) := fun x hx =>
    Or.inr (Or.inl hx)
  refine _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet_congr (Set.union_subset ?_ (Set.union_subset ?_ ?_)) (Set.union_subset ?_ ?_)
  · exact fun x hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inl (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inl hx)))
  · refine _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet_subset_of_subset (Set.union_subset ?_ (Set.union_subset ?_ ?_))
    · exact fun x hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inl (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inl hx)))
    · exact fun x hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inl (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (hX x hx)))
    · exact fun x hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inr hx)
  · exact fun x hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inl (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inr (Or.inr hx))))
  · refine _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.integralClosureOfSet_subset_of_subset (Set.union_subset ?_ (Set.union_subset ?_ ?_))
    · exact fun x hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inl hx)
    · exact fun x hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inr (Or.inl (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inr (Or.inl hx)))))
    · exact fun x hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inr (Or.inr hx))
  · exact fun x hx => _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inr (Or.inl (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inr (Or.inr hx)))))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.laurentToMonomialFractionField_monomialInverse {A : Type u} [CommRing A] [IsDomain A] {r : ℕ} (c : FractionRing A) (n : Fin r → ℤ)
    (hc : c ≠ 0) : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) = Ring.inverse (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (AddMonoidAlgebra.single n c)) := by
  rw [Ring.inverse_eq_inv']
  have h : _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (AddMonoidAlgebra.single n c) * _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) = 1 := by
    rw [← map_mul, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_inv_cancel₀ hc]
    exact map_one _
  exact (inv_eq_of_mul_eq_one_right h).symm

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfBlowupAlgebra {A : Type u} [CommRing A] [Algebra A L] (X : Subalgebra A L) (G : Set L) (g : L) :
    (X : Set L) ⊆ (_root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra (X : Set L) G g : Subalgebra A L) := fun x hx => by
  have h := _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.coe_integralClosureOfBlowupAlgebra_eq (A := A) (X : Set L) G g
  change x ∈ ((_root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra (X : Set L) G g : Subalgebra A L) : Set L)
  rw [h]
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.subset_integralClosureOfSet _ (Or.inr (Or.inl hx))

end

def _root_.Desingularization.FunctorialResolution.LaurentCharts.NormalizedGradedBlowupMatchesChartPart : Prop :=
  ∀ (k A : Type u) [Field k] [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] (r : ℕ)
    (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (X : Subalgebra A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (τ : Fin r → FractionRing A),
    _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = _root_.Desingularization.FunctorialResolution.LaurentCharts.laurentIntegralPart X τ →
    ∀ (G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (c : FractionRing A) (n : Fin r → ℤ), c ≠ 0 →
      _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup R G c n : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) =
        _root_.Desingularization.FunctorialResolution.LaurentCharts.laurentIntegralPart (_root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra (X : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r '' G) (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r (AddMonoidAlgebra.single n c))) τ

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.image_normalizedGradedBlowup_eq_chartPart : _root_.Desingularization.FunctorialResolution.LaurentCharts.NormalizedGradedBlowupMatchesChartPart.{u} := by
  intro k A _ _ _ _ r R X τ hR G c n hc
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.image_normalizedGradedBlowup_eq k A r (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r) (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentEmbedding_injective (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r) _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_constant _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_laurentVariable_mul) _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_constant _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_laurentVariable_mul R G c n hc, _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.chartPart_integralClosureOfBlowupAlgebra,
    Set.image_union, hR, ← _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.laurentToMonomialFractionField_monomialInverse c n hc, Set.image_image, Set.image_image]
  have e : (fun x => (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r) (x * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n)) = (fun x => (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r) x * (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n)) :=
    funext fun x => map_mul _ _ _
  rw [e]
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.setOf_isIntegral_adjoin_int_eq _

end

end Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupSequences.IntegralClosureOfSets
