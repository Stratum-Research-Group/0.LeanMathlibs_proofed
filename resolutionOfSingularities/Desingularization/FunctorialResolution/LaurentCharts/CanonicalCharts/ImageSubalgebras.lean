import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.IntegralClosureOfBlowupAlgebra
import Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.AdjoinInverse
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.SpanMonotonicity
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.MonicRoots
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.MonomialFractionField
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.PolynomialEmbedding
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IntegralClosedness
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.ImageSubalgebras
universe u

section

open AddMonoidAlgebra

section

variable {B : Type u} [CommRing B] [IsDomain B] {k : Type u} [Field k] [Algebra k (FractionRing B)] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentToMonomialFractionField_injective : Function.Injective (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField B r) := _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentEmbedding_injective (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField B r) (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_constant (A := B)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_laurentVariable_mul (A := B))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.algebraMap_monomialFractionField_eq (b : B) : algebraMap B (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r) b = _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField B r (single 0 (algebraMap B _ b)) := by
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_constant, IsScalarTower.algebraMap_apply B (MvPolynomial (Fin r) B) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r), MvPolynomial.algebraMap_eq]

noncomputable def _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.imageSubalgebra (Y : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing B) r))
    (hB : ∀ b : B, (single 0 (algebraMap B _ b) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing B) r) ∈ Y) : Subalgebra B (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r) where
  carrier := _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField B r '' (Y : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing B) r))
  mul_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x * y, Y.mul_mem hx hy, map_mul _ _ _⟩
  one_mem' := ⟨1, Y.one_mem, map_one _⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, Y.add_mem hx hy, map_add _ _ _⟩
  zero_mem' := ⟨0, Y.zero_mem, map_zero _⟩
  algebraMap_mem' := fun b => ⟨_, hB b, (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.algebraMap_monomialFractionField_eq b).symm⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mem_imageSubalgebra {Y : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing B) r)} {hB} {y : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r} :
    y ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.imageSubalgebra Y hB ↔ ∃ x ∈ Y, _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField B r x = y := Iff.rfl

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.mem_imageSubalgebra_of_isIntegral (Y : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing B) r)) (hB) (hY : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsIntegrallyClosedIn Y)
    (y : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r) (hy : IsIntegral (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.imageSubalgebra Y hB) y) : y ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.imageSubalgebra Y hB := by
  classical
  set S := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.imageSubalgebra Y hB
  obtain ⟨p, hp, hpy⟩ := hy
  have hco : ∀ i, (p.map (algebraMap S (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r))).coeff i ∈ Set.range (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField B r) := fun i => by
    rw [Polynomial.coeff_map]
    obtain ⟨x, _, hx⟩ := (p.coeff i).2
    exact ⟨x, hx⟩
  obtain ⟨w, rfl⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.mem_range_of_monic_eval_eq_zero (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField B r) (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_constant (A := B)) (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField_laurentVariable_mul (A := B)) _ (hp.map _) hco _
    (by rw [Polynomial.eval_map]; exact hpy)
  refine ⟨w, hY w ?_, rfl⟩
  let e : Y →+* S :=
    { toFun := fun x => ⟨_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField B r x, x, x.2, rfl⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ _ _) }
  have he : Function.Surjective e := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have hinj : Function.Injective e := fun x y h => Subtype.ext (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentToMonomialFractionField_injective (congrArg Subtype.val h))
  let eq := RingEquiv.ofBijective e ⟨hinj, he⟩
  refine ⟨p.map (eq.symm : S →+* Y), hp.map _, ?_⟩
  apply _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.laurentToMonomialFractionField_injective
  rw [map_zero, Polynomial.hom_eval₂, Polynomial.eval₂_map]
  have hc : ((_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField B r).comp (algebraMap Y (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing B) r))).comp (eq.symm : S →+* Y) =
      algebraMap S (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r) := by
    ext x
    obtain ⟨y, rfl⟩ := eq.surjective x
    simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply]
    rfl
  rw [hc]
  exact hpy

end

section

variable {K' L : Type u} [CommRing K'] [CommRing L]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.isIntegral_map_of_forall_map_mem_subalgebra {A B : Type u} [CommRing A] [CommRing B] [Algebra A K'] [Algebra B L]
    (S : Subalgebra A K') (R : Subalgebra B L) (ψ : K' →+* L) (hS : ∀ x ∈ S, ψ x ∈ R) {x : K'}
    (hx : IsIntegral S x) : IsIntegral R (ψ x) := by
  obtain ⟨p, hp, hpx⟩ := hx
  let f : S →+* R := (ψ.comp (algebraMap S K')).codRestrict R (fun x => hS x x.2)
  refine ⟨p.map f, hp.map f, ?_⟩
  rw [Polynomial.eval₂_map]
  have hc : (algebraMap R L).comp f = ψ.comp (algebraMap S K') := rfl
  rw [hc, ← Polynomial.hom_eval₂, hpx, map_zero]

end

section

variable {A B : Type u} [CommRing A] [CommRing B] {K' L : Type u} [Field K'] [Field L] [Algebra A K'] [Algebra B L]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.map_integralClosureOfBlowupAlgebra_le {m : ℕ} (cc : Fin m → K') (i : Fin m) (ψ : K' →+* L) (R : Subalgebra B L)
    (hR : ∀ x : L, IsIntegral R x → x ∈ R) {e : L} (heR : e ∈ R) (he0 : e ≠ 0)
    (hA : ∀ a : A, ψ (algebraMap A K' a) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv R e)
    (hcc : ∀ j, ψ (cc j * (cc i)⁻¹) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv R e) :
    ∀ x ∈ _root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra (A := A) (Set.range (algebraMap A K')) (Set.range cc) (cc i),
      ψ x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.adjoinInv R e := by
  intro x hx
  have hx' : IsIntegral (Algebra.adjoin A (Set.range (algebraMap A K') ∪
      (fun n => n * Ring.inverse (cc i)) '' Set.range cc)) x := by
    simpa [_root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra, Subalgebra.mem_restrictScalars, mem_integralClosure_iff] using hx
  refine _root_.Desingularization.FunctorialResolution.LaurentCharts.AdjoinInverse.mem_adjoinInv_of_isIntegral hR heR he0 _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.isIntegral_map_of_forall_map_mem_subalgebra _ _ ψ (fun y hy => ?_) hx')
  induction hy using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with ⟨a, rfl⟩ | ⟨_, ⟨j, rfl⟩, rfl⟩
    · exact hA a
    · rw [Ring.inverse_eq_inv']; exact hcc j
  | algebraMap a => exact hA a
  | add a b _ _ ha hb => rw [map_add]; exact Subalgebra.add_mem _ ha hb
  | mul a b _ _ ha hb => rw [map_mul]; exact Subalgebra.mul_mem _ ha hb

end

end

end Desingularization.FunctorialResolution.LaurentCharts.CanonicalCharts.ImageSubalgebras
