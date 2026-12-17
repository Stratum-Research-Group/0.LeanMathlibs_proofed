import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.GenericPoint
import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.NonzeroMinor
universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.EndomorphismAlgebraicity
open MvPolynomial

theorem apply_of_notMem {K L : Type u} [Field K] [Field L] [Algebra K L] {Z : Type} {ι : Type u}
    (eK : Module.Basis ι K L) (H : MvPolynomial Z L) (b : ι) (hb : b ∉ seriesCoeff eK H) : polynomialCoeff eK H b = 0 := by
  classical
  ext β
  rw [coeff_charpoly, MvPolynomial.coeff_zero_apply]
  by_cases hβ : β ∈ H.support
  · by_contra h
    exact hb (Finset.mem_biUnion.mpr ⟨β, hβ, Finsupp.mem_support_iff.mpr h⟩)
  · rw [MvPolynomial.notMem_support_iff.mp hβ, map_zero, Finsupp.zero_apply]

theorem coord_repr {K L : Type u} [Field K] [Field L] [Algebra K L] {Z : Type} {ι : Type u}
    (eK : Module.Basis ι K L) (G : Z → K) (H : MvPolynomial Z L) (b : ι) :
    eK.repr (eval (fun z => algebraMap K L (G z)) H) b = eval G (polynomialCoeff eK H b) := by
  classical
  rw [eval_coords eK G H]
  have hsum : ∑ b' ∈ seriesCoeff eK H, eK b' * algebraMap K L (eval G (polynomialCoeff eK H b')) =
      ∑ b' ∈ seriesCoeff eK H, eval G (polynomialCoeff eK H b') • eK b' := by
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [Algebra.smul_def, mul_comm]
  rw [hsum, map_sum]
  simp only [map_smul, Module.Basis.repr_self]
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [apply_of_notMem eK H b h, map_zero]

theorem cramer_row {κ K L : Type u} [Field κ] [Field K] [Field L] [Algebra κ K] [Algebra K L]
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
  set S := (Finset.univ.biUnion fun l => seriesCoeff eK (Qh l)) ∪ seriesCoeff eK Ph
  set Gk : Γ' → Z → K := fun g z => algebraMap κ K (Gm g z)
  have hev : ∀ g (H : MvPolynomial Z L), eval (fun z => algebraMap κ L (Gm g z)) H =
      eval (fun z => algebraMap K L (Gk g z)) H := by
    intro g H
    rw [show (fun z => algebraMap K L (Gk g z)) = fun z => algebraMap κ L (Gm g z) from
      funext fun z => (IsScalarTower.algebraMap_apply κ K L _).symm]
  let q : Γ' → Matrix (Fin m) S K := fun g l b => eval (Gk g) (polynomialCoeff eK (Qh l) b)
  let pv : Γ' → S → K := fun g b => eval (Gk g) (polynomialCoeff eK Ph b)
  have hcoord : ∀ g (H : MvPolynomial Z L) (b : Module.Basis.ofVectorSpaceIndex K L),
      eK.repr (eval (fun z => algebraMap κ L (Gm g z)) H) b = eval (Gk g) (polynomialCoeff eK H b) := by
    intro g H b
    rw [hev]
    exact coord_repr eK (Gk g) H b
  have hsol : ∀ g b, ∑ l, Arow g l * q g l b = pv g b := by
    intro g b
    have hh := congrArg (fun y => eK.repr y b) (h1 g)
    simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
      hcoord] at hh
    exact hh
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
      · have hh := congrFun hc ⟨b, hb⟩
        simpa [Finset.sum_apply, q, Matrix.row] using hh
      · refine Finset.sum_eq_zero fun l _ => ?_
        rw [apply_of_notMem eK (Qh l) b (fun h => hb (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, h⟩))), map_zero, mul_zero]
    exact Fintype.linearIndependent_iff.mp (h2 g) c hz
  obtain ⟨β, hβ, hform⟩ := cramer_mem_coefficientIdeal U q pv Arow hind hsol
  let Md : Matrix (Fin m) (Fin m) (MvPolynomial Z K) := Matrix.of fun l k => polynomialCoeff eK (Qh l) (β k)
  refine ⟨Md.det, fun l => (Md.updateRow l (fun k => polynomialCoeff eK Ph (β k))).det, ?_, ?_⟩
  · filter_upwards [hβ] with g hg
    have e : (eval fun z => algebraMap κ K (Gm g z)).mapMatrix Md =
        Matrix.of fun l k => q g l (β k) := by
      ext l k
      rfl
    rw [RingHom.map_det, e]
    exact hg
  · filter_upwards [hβ] with g hg l
    have e : (eval fun z => algebraMap κ K (Gm g z)).mapMatrix Md =
        Matrix.of fun l k => q g l (β k) := by
      ext l k
      rfl
    have e' : (eval fun z => algebraMap κ K (Gm g z)).mapMatrix
        (Md.updateRow l (fun k => polynomialCoeff eK Ph (β k))) =
          (Matrix.of fun l' k => q g l' (β k)).updateRow l (fun k => pv g (β k)) := by
      ext i k
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.updateRow_apply]
      split_ifs <;> rfl
    rw [RingHom.map_det, RingHom.map_det, e, e']
    exact hform g hg l

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.EndomorphismAlgebraicity
