import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.WeightedGaussCompletion.UltrafilterGenericPoint
import Desingularization.SemistableReduction.WeightedGaussCompletion.CramerRule

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.UltraproductGenericPoint
open MvPolynomial

theorem coordinatePolynomial_eq_zero_of_notMem {K L : Type u} [Field K] [Field L] [Algebra K L] {Z : Type} {ι : Type u}
    (eK : Module.Basis ι K L) (H : MvPolynomial Z L) (b : ι) (hb : b ∉ Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.coordSupport eK H) : Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.coordPolynomial eK H b = 0 := by
  classical
  ext β
  rw [Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.coeff_coordPolynomial, MvPolynomial.coeff_zero_apply]
  by_cases hβ : β ∈ H.support
  · by_contra h
    exact hb (Finset.mem_biUnion.mpr ⟨β, hβ, Finsupp.mem_support_iff.mpr h⟩)
  · rw [MvPolynomial.notMem_support_iff.mp hβ, map_zero, Finsupp.zero_apply]

theorem repr_eval_algebraMap_eq_eval_coordinatePolynomial {K L : Type u} [Field K] [Field L] [Algebra K L] {Z : Type} {ι : Type u}
    (eK : Module.Basis ι K L) (G : Z → K) (H : MvPolynomial Z L) (b : ι) :
    eK.repr (eval (fun z => algebraMap K L (G z)) H) b = eval G (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.coordPolynomial eK H b) := by
  classical
  rw [eval_algebraMap_eq_sum_basis_mul eK G H]
  have : ∑ b' ∈ Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.coordSupport eK H, eK b' * algebraMap K L (eval G (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.coordPolynomial eK H b')) =
      ∑ b' ∈ Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.coordSupport eK H, eval G (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.coordPolynomial eK H b') • eK b' := by
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [Algebra.smul_def, mul_comm]
  rw [this, map_sum]
  simp only [map_smul, Module.Basis.repr_self]
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [coordinatePolynomial_eq_zero_of_notMem eK H b h, map_zero]

theorem exists_eventually_mul_eval_eq_of_linearIndependent {κ K L : Type u} [Field κ] [Field K] [Field L] [Algebra κ K] [Algebra K L]
    [Algebra κ L] [IsScalarTower κ K L] {Z : Type} {Γ' : Type u} (U : Ultrafilter Γ')
    (Gm : Γ' → Z → κ) {m : ℕ} (Qh : Fin m → MvPolynomial Z L) (Ph : MvPolynomial Z L)
    (Arow : Γ' → Fin m → K)
    (h1 : ∀ g, ∑ l, Arow g l • eval (fun z => algebraMap κ L (Gm g z)) (Qh l) =
      eval (fun z => algebraMap κ L (Gm g z)) Ph)
    (h2 : ∀ g, LinearIndependent K (fun l => eval (fun z => algebraMap κ L (Gm g z)) (Qh l))) :
    ∃ (d : MvPolynomial Z K) (a : Fin m → MvPolynomial Z K),
      (∀ᶠ g in (U : Filter Γ'), eval (fun z => algebraMap κ K (Gm g z)) d ≠ 0) ∧
      ∀ᶠ g in (U : Filter Γ'), ∀ l, Arow g l * eval (fun z => algebraMap κ K (Gm g z)) d =
        eval (fun z => algebraMap κ K (Gm g z)) (a l) := by
  classical
  set eK := Module.Basis.ofVectorSpace K L
  set S := (Finset.univ.biUnion fun l => Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.coordSupport eK (Qh l)) ∪ Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.coordSupport eK Ph
  set Gk : Γ' → Z → K := fun g z => algebraMap κ K (Gm g z)
  have hev : ∀ g (H : MvPolynomial Z L), eval (fun z => algebraMap κ L (Gm g z)) H =
      eval (fun z => algebraMap K L (Gk g z)) H := by
    intro g H
    rw [show (fun z => algebraMap K L (Gk g z)) = fun z => algebraMap κ L (Gm g z) from
      funext fun z => (IsScalarTower.algebraMap_apply κ K L _).symm]
  let q : Γ' → Matrix (Fin m) S K := fun g l b => eval (Gk g) (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.coordPolynomial eK (Qh l) b)
  let pv : Γ' → S → K := fun g b => eval (Gk g) (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.coordPolynomial eK Ph b)
  have hcoord : ∀ g (H : MvPolynomial Z L) (b : Module.Basis.ofVectorSpaceIndex K L),
      eK.repr (eval (fun z => algebraMap κ L (Gm g z)) H) b = eval (Gk g) (Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.coordPolynomial eK H b) := by
    intro g H b; rw [hev]; exact repr_eval_algebraMap_eq_eval_coordinatePolynomial eK (Gk g) H b
  have hsol : ∀ g b, ∑ l, Arow g l * q g l b = pv g b := by
    intro g b
    have := congrArg (fun y => eK.repr y b) (h1 g)
    simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
      hcoord] at this
    exact this
  have hind : ∀ g, LinearIndependent K (q g).row := by
    intro g
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hz : ∑ l, c l • eval (fun z => algebraMap κ L (Gm g z)) (Qh l) = 0 := by
      apply eK.repr.injective
      ext b
      simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
        hcoord, map_zero, Finsupp.zero_apply]
      by_cases hb : b ∈ S
      · have := congrFun hc ⟨b, hb⟩
        simpa [Finset.sum_apply, q, Matrix.row] using this
      · refine Finset.sum_eq_zero fun l _ => ?_
        rw [coordinatePolynomial_eq_zero_of_notMem eK (Qh l) b (fun h => hb (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, h⟩))), map_zero, mul_zero]
    exact Fintype.linearIndependent_iff.mp (h2 g) c hz
  obtain ⟨β, hβ, hform⟩ := exists_cols_eventually_det_ne_zero_and_cramer U q pv Arow hind hsol
  let Md : Matrix (Fin m) (Fin m) (MvPolynomial Z K) := Matrix.of fun l k => Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.coordPolynomial eK (Qh l) (β k)
  refine ⟨Md.det, fun l => (Md.updateRow l (fun k => Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.coordPolynomial eK Ph (β k))).det, ?_, ?_⟩
  · filter_upwards [hβ] with g hg
    have e : (eval fun z => algebraMap κ K (Gm g z)).mapMatrix Md = Matrix.of fun l k => q g l (β k) := by
      ext l k; rfl
    rw [RingHom.map_det, e]; exact hg
  · filter_upwards [hβ] with g hg l
    have e : (eval fun z => algebraMap κ K (Gm g z)).mapMatrix Md = Matrix.of fun l k => q g l (β k) := by
      ext l k; rfl
    have e' : (eval fun z => algebraMap κ K (Gm g z)).mapMatrix
        (Md.updateRow l (fun k => Desingularization.PowerSeriesHomomorphisms.GaussNormExtension.coordPolynomial eK Ph (β k))) =
          (Matrix.of fun l' k => q g l' (β k)).updateRow l (fun k => pv g (β k)) := by
      ext i k
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.updateRow_apply]
      split_ifs <;> rfl
    rw [RingHom.map_det, RingHom.map_det, e, e']
    exact hform g hg l

end Desingularization.SemistableReduction.AdditivePolynomials.UltraproductGenericPoint
