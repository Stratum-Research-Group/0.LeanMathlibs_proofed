import Desingularization.OrthogonalPBasis.TaylorMap
import Desingularization.LogResolution.OrthonormalPBasis.TaylorFrameApproximation
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.OrthonormalPBasisResidue
open Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap

section
variable {n : ℕ} {E : Type u} [Field E] (K : Subfield E)

def CoeffsMem (f : MvPowerSeries (Fin n) E) : Prop := ∀ I, coeff I f ∈ K

lemma coeffsMem_add {f g : MvPowerSeries (Fin n) E} (hf : CoeffsMem K f) (hg : CoeffsMem K g) : CoeffsMem K (f + g) :=
  fun I => by rw [map_add]; exact K.add_mem (hf I) (hg I)

lemma coeffsMem_mul {f g : MvPowerSeries (Fin n) E} (hf : CoeffsMem K f) (hg : CoeffsMem K g) : CoeffsMem K (f * g) :=
  fun I => by
    classical
    rw [coeff_mul]; exact K.sum_mem fun x _ => K.mul_mem (hf _) (hg _)

lemma coeffsMem_C {c : E} (hc : c ∈ K) : CoeffsMem K (C c : MvPowerSeries (Fin n) E) := fun I => by
  classical
  rw [coeff_C]; split_ifs; exacts [hc, K.zero_mem]

lemma coeffsMem_one : CoeffsMem K (1 : MvPowerSeries (Fin n) E) := by
  simpa using coeffsMem_C K (n := n) K.one_mem

lemma coeffsMem_X (m : Fin n) : CoeffsMem K (X m : MvPowerSeries (Fin n) E) := fun I => by
  classical
  rw [coeff_X]; split_ifs; exacts [K.one_mem, K.zero_mem]

lemma coeffsMem_pow {f : MvPowerSeries (Fin n) E} (hf : CoeffsMem K f) (k : ℕ) : CoeffsMem K (f ^ k) := by
  induction k with
  | zero => simpa using coeffsMem_one K
  | succ k ih => rw [pow_succ]; exact coeffsMem_mul K ih hf

lemma coeffsMem_prod {ι : Type*} (s : Finset ι) {f : ι → MvPowerSeries (Fin n) E}
    (hf : ∀ i ∈ s, CoeffsMem K (f i)) : CoeffsMem K (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeffsMem_one K
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact coeffsMem_mul K (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma coeffsMem_sum {ι : Type*} (s : Finset ι) {f : ι → MvPowerSeries (Fin n) E}
    (hf : ∀ i ∈ s, CoeffsMem K (f i)) : CoeffsMem K (∑ i ∈ s, f i) := fun I => by
  rw [map_sum]; exact K.sum_mem fun i hi => hf i hi I

end

variable {n p : ℕ} [hp : Fact p.Prime] {E : Type u} [NormedField E] [CharP E p] {z : Fin n → E}

lemma coeffsMem_truncatedTaylorMap (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z) (K : Subfield E) (hzK : ∀ s, z s ∈ K)
    (hK : ∀ x ∈ K, ∃ a : (Fin n → Fin p) → E, (∀ I, a I ∈ K) ∧
      x = ∑ I, (∏ s, z s ^ (I s : ℕ)) * a I ^ p) :
    ∀ N, ∀ x ∈ K, CoeffsMem K (Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.truncatedTaylorMap hu N x) := by
  intro N
  induction N with
  | zero => intro x hx; rw [Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.truncatedTaylorMap_zero_eq_C]; exact coeffsMem_C K hx
  | succ N ih =>
    intro x hx
    obtain ⟨a, haK, ha⟩ := hK x hx
    have hex : Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.pthPowerExpansion hu x = a := Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.pthPowerExpansion_eq_of_eq_sum hu a ha
    rw [Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.truncatedTaylorMap_succ, hex]
    refine coeffsMem_sum K _ fun I _ => coeffsMem_mul K ?_ (coeffsMem_pow K (ih _ (haK I)) _)
    exact coeffsMem_prod K _ fun m _ => coeffsMem_pow K (coeffsMem_add K (coeffsMem_C K (hzK m)) (coeffsMem_X K m)) _

theorem exists_taylorMap_orthonormalPBasis : ExistsTaylorMapOrthonormalPBasis.{u} p := by
  intro E _ _ _ n z hu
  refine ⟨Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.taylorMap hu, Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.constantCoeff_taylorMap hu, Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.taylorMap_basis hu, Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.norm_coeff_taylorMap_le hu, ?_⟩
  intro K hzK hK x hx I Ω _ ι₁ ι₂ hι
  apply hι
  rw [Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap.taylorMap_apply, coeff_apply]
  exact coeffsMem_truncatedTaylorMap hu K hzK hK _ x hx I

end Desingularization.LogResolution.AdditivePolynomials.OrthonormalPBasisResidue
