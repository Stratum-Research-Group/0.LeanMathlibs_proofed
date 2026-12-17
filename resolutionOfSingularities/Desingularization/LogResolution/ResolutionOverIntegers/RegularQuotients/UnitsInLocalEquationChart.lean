import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TorusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.GradingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.VarietyProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.LaurentEvaluationPrimes
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem mem_spanIn_singleton_iff {R : Subalgebra Λ K} {m z : K} : z ∈ spanIn R {m} ↔ ∃ c ∈ R, z = c * m := by
  unfold spanIn; rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a, a.2, rfl⟩
  · rintro ⟨c, hc, rfl⟩; exact ⟨⟨c, hc⟩, rfl⟩

theorem mem_spanIn_singleton_self {R : Subalgebra Λ K} (m : K) : m ∈ spanIn R {m} := Submodule.subset_span rfl

theorem mul_mem_nonUnitsIn {R : Subalgebra Λ K} {s x : K} (hs : s ∈ R) (hx : x ∈ nonUnitsIn R) : s * x ∈ nonUnitsIn R := by
  refine ⟨R.mul_mem hs hx.1, fun hu => hx.2 ⟨hx.1, ?_, ?_⟩⟩
  · intro h0; exact hu.2.1 (by rw [h0, mul_zero])
  · have hs0 : s ≠ 0 := fun h0 => hu.2.1 (by rw [h0, zero_mul])
    have : x⁻¹ = s * (s * x)⁻¹ := by
      have hx0 : x ≠ 0 := fun h0 => hu.2.1 (by rw [h0, mul_zero])
      field_simp
    rw [this]; exact R.mul_mem hs hu.2.2

theorem isUnitIn_inv {R : Subalgebra Λ K} {u : K} (h : IsUnitIn R u) : IsUnitIn R u⁻¹ :=
  ⟨h.2.2, inv_ne_zero h.2.1, by rw [inv_inv]; exact h.1⟩

theorem isUnitIn_mul {R : Subalgebra Λ K} {f g : K} (hf : IsUnitIn R f) (hg : IsUnitIn R g) : IsUnitIn R (f * g) :=
  ⟨R.mul_mem hf.1 hg.1, mul_ne_zero hf.2.1 hg.2.1, by rw [mul_inv]; exact R.mul_mem hf.2.2 hg.2.2⟩

theorem isUnitIn_one (R : Subalgebra Λ K) : IsUnitIn R 1 := ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem isUnitIn_zpow {R : Subalgebra Λ K} {u : K} (h : IsUnitIn R u) (n : ℤ) : IsUnitIn R (u ^ n) := by
  have hp : ∀ m : ℕ, IsUnitIn R (u ^ m) := fun m => by
    induction m with
    | zero => rw [pow_zero]; exact isUnitIn_one R
    | succ m ih => rw [pow_succ]; exact isUnitIn_mul ih h
  cases n with
  | ofNat m => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hp m
  | negSucc m => rw [zpow_negSucc]; exact isUnitIn_inv (hp _)

theorem isUnitIn_prod {R : Subalgebra Λ K} {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, IsUnitIn R (f i)) :
    IsUnitIn R (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact isUnitIn_one R
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isUnitIn_mul (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem mul_mem_nonUnitsIn_of_isUnitIn {R : Subalgebra Λ K} {x u : K} (hx : x ∈ nonUnitsIn R) (hu : IsUnitIn R u) : x * u ∈ nonUnitsIn R := by
  rw [mul_comm]; exact mul_mem_nonUnitsIn hu.1 hx

theorem isUnitIn_div_of_spanIn_eq {R : Subalgebra Λ K} {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : spanIn R {a} = spanIn R {b}) : IsUnitIn R (b / a) := by
  obtain ⟨c, hc, hbc⟩ := mem_spanIn_singleton_iff.1 (h ▸ mem_spanIn_singleton_self (R := R) b)
  obtain ⟨c', hc', hac⟩ := mem_spanIn_singleton_iff.1 (h.symm ▸ mem_spanIn_singleton_self (R := R) a)
  refine ⟨?_, div_ne_zero hb ha, ?_⟩
  · rw [hbc, mul_div_assoc, div_self ha, mul_one]; exact hc
  · rw [inv_div, hac, mul_div_assoc, div_self hb, mul_one]; exact hc'

end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K] {jj r : ℕ}
  {G : TorusGrading Λ K jj} {X : PointSpace Λ K} {π : IdealSheaf Λ K} {E : Fin r → Subalgebra Λ K} {α : Fin r → ℕ}

theorem le_of_mem_spec (hb : ChartAxioms Λ) {B R : Subalgebra Λ K} (h : R ∈ spec B) : B ≤ R := (hb.spec_iff.1 h).2.1

theorem coord_mem_nonUnitsIn_of_isLocalEquationChart {B : Subalgebra Λ K} {x : Fin r → K} (hT : IsLocalEquationChart G X π E α B x) {i : Fin r}
    (hE : E i ∈ spec B) : x i ∈ nonUnitsIn (E i) := by
  have h := (hT.2.2.2.2.2 (E i) hE i).1 le_rfl
  have : x i ∈ spanIn (E i) {x i} := mem_spanIn_singleton_self _
  rw [h] at this; exact this.2

theorem isUnitIn_coord_div_of_isLocalEquationChart {Ba Bb : Subalgebra Λ K} {xa xb : Fin r → K} (hTa : IsLocalEquationChart G X π E α Ba xa)
    (hTb : IsLocalEquationChart G X π E α Bb xb) {E' : Subalgebra Λ K} (hEa : E' ∈ spec Ba) (hEb : E' ∈ spec Bb) (j : Fin r) :
    IsUnitIn E' (xb j / xa j) := by
  by_cases h : E' ≤ E j
  · exact isUnitIn_div_of_spanIn_eq (hTa.2.2.2.1 j).2.1 (hTb.2.2.2.1 j).2.1
      (((hTa.2.2.2.2.2 E' hEa j).1 h).trans ((hTb.2.2.2.2.2 E' hEb j).1 h).symm)
  · rw [div_eq_mul_inv]
    exact isUnitIn_mul ((hTb.2.2.2.2.2 E' hEb j).2 h) (isUnitIn_inv ((hTa.2.2.2.2.2 E' hEa j).2 h))

theorem div_coord_mem_of_mem_nonUnitsIn (hb : ChartAxioms Λ) (hv : VarietyProperties Λ) (hX : IsNormalVariety X) {B : Subalgebra Λ K} {x : Fin r → K}
    (hT : IsLocalEquationChart G X π E α B x) {i : Fin r} (hEi : E i ∈ X) {g : K} (hg : g ∈ B)
    (hN : E i ∈ spec B → g ∈ nonUnitsIn (E i)) : g / x i ∈ B := by
  rw [hb.mem_local]
  intro R hR
  have hgR : g ∈ R := le_of_mem_spec hb hR hg
  by_cases h : R ≤ E i
  · have hE : E i ∈ spec B := hv.chart_mem hX hT.2.2.1 hEi ((le_of_mem_spec hb hR).trans h)
    have hs := (hT.2.2.2.2.2 R hR i).1 h
    have : g ∈ spanIn R {x i} := by rw [hs]; exact ⟨hgR, hN hE⟩
    obtain ⟨c, hc, hgc⟩ := mem_spanIn_singleton_iff.1 this
    rw [hgc, mul_div_assoc, div_self (hT.2.2.2.1 i).2.1, mul_one]; exact hc
  · rw [div_eq_mul_inv]; exact R.mul_mem hgR ((hT.2.2.2.2.2 R hR i).2 h).2.2

end
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.LaurentEvaluationPrimes
