import Desingularization.SemistableReduction.InitialFrames.SubstTaylorRingHom
import Desingularization.SemistableReduction.InitialFrames.SubtowerCoeffBound
import Desingularization.PowerSeriesOrder.TranscendenceDegreeBound
import Desingularization.SemistableReduction.TaylorPolydiscs.ResidueSubfield
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.OrthonormalFamilies
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : PowerSeriesModel p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E}

def MemPointSpan (L : FieldTower S₀ hj w₀ E) (M : IntermediateField k K) (x : E.Q) : Prop :=
  ∃ (r : ℕ) (a : Fin r → E.Q) (g : Fin r → M), (∀ i, a i ∈ L.K') ∧ x = ∑ i, a i * L.η (g i)

variable {M : IntermediateField k K}

theorem MemPointSpan.point (g : M) : MemPointSpan L M (L.η g) :=
  ⟨1, fun _ => 1, fun _ => g, fun _ => L.K'.one_mem, by simp⟩

theorem MemPointSpan.of_mem_baseField {c : E.Q} (hc : c ∈ L.K') : MemPointSpan L M c :=
  ⟨1, fun _ => c, fun _ => 1, fun _ => hc, by simp⟩

theorem MemPointSpan.add {x y : E.Q} (hx : MemPointSpan L M x) (hy : MemPointSpan L M y) : MemPointSpan L M (x + y) := by
  obtain ⟨r, a, g, ha, rfl⟩ := hx
  obtain ⟨r', a', g', ha', rfl⟩ := hy
  refine ⟨r + r', Fin.append a a', Fin.append g g', fun i => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]; exact ha i
    · rw [Fin.append_right]; exact ha' i
  · rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]

theorem MemPointSpan.mul {x y : E.Q} (hx : MemPointSpan L M x) (hy : MemPointSpan L M y) : MemPointSpan L M (x * y) := by
  obtain ⟨r, a, g, ha, rfl⟩ := hx
  obtain ⟨r', a', g', ha', rfl⟩ := hy
  let e := finProdFinEquiv (m := r) (n := r')
  refine ⟨r * r', fun i => a (e.symm i).1 * a' (e.symm i).2, fun i => g (e.symm i).1 * g' (e.symm i).2,
    fun i => L.K'.mul_mem (ha _) (ha' _), ?_⟩
  rw [Equiv.sum_comp e.symm (fun x => a x.1 * a' x.2 * L.η ((g x.1 * g' x.2 : M) : K)),
    Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i' _ => ?_
  simp only [IntermediateField.coe_mul, map_mul]; ring

theorem MemPointSpan.const_mul {c x : E.Q} (hc : c ∈ L.K') (hx : MemPointSpan L M x) : MemPointSpan L M (c * x) :=
  (MemPointSpan.of_mem_baseField hc).mul hx

theorem MemPointSpan.pow {x : E.Q} (hx : MemPointSpan L M x) (e : ℕ) : MemPointSpan L M (x ^ e) := by
  induction e with
  | zero => simpa using (MemPointSpan.of_mem_baseField (L := L) (M := M) L.K'.one_mem)
  | succ e ih => rw [pow_succ]; exact ih.mul hx

theorem MemPointSpan.sum {ι : Type*} (s : Finset ι) (f : ι → E.Q) (h : ∀ i ∈ s, MemPointSpan L M (f i)) :
    MemPointSpan L M (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (MemPointSpan.of_mem_baseField (L := L) (M := M) L.K'.zero_mem)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem MemPointSpan.prod {ι : Type*} (s : Finset ι) (f : ι → E.Q) (h : ∀ i ∈ s, MemPointSpan L M (f i)) :
    MemPointSpan L M (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (MemPointSpan.of_mem_baseField (L := L) (M := M) L.K'.one_mem)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem MemPointSpan.eval {s : ℕ} {y : Fin s → E.Q} (hy : ∀ l, MemPointSpan L M (y l)) (G : MvPolynomial (Fin s) E.Q)
    (hG : ∀ I, G.coeff I ∈ L.K') : MemPointSpan L M (MvPolynomial.eval y G) := by
  rw [MvPolynomial.eval_eq]
  exact MemPointSpan.sum _ _ fun I _ => MemPointSpan.const_mul (hG I) (MemPointSpan.prod _ _ fun l _ => (hy l).pow _)

theorem mem_completedField_of_memPointSpan (Y : TaylorData L) {x : E.Q} (hx : MemPointSpan L M x) : x ∈ L.KK := by
  obtain ⟨r, a, g, ha, rfl⟩ := hx
  exact sum_mem fun i _ => mul_mem (L.le₂ (ha i)) (Y.L_le (g i))
end
end Desingularization.SemistableReduction.AffinoidFrames.OrthonormalFamilies
