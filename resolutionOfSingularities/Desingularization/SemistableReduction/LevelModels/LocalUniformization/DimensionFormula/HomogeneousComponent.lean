import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ModelRing
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.HomogeneousComponents
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {r c d : ℕ}

abbrev allOnesVertex (r : ℕ) : Fin 1 → Fin r → kˣ := fun _ _ => 1

theorem mem_coeffSubalgebra_allOnesVertex_iff {x : ModelRing k r c d} :
    x ∈ (coeffSubalgebra (allOnesVertex (k := k) r) : Subalgebra vk.integer (ModelRing k r c d)) ↔ ∀ u, vk (x.coeff u) ≤ 1 := by
  constructor
  · intro h u; simpa using h u 0
  · intro h u s; simpa using h u

theorem exists_valuation_coeff_mul_eq_one {x y : ModelRing k r c d} (hx : ∀ u, vk (x.coeff u) ≤ 1) (hy : ∀ u, vk (y.coeff u) ≤ 1)
    (hx1 : ∃ u, vk (x.coeff u) = 1) (hy1 : ∃ u, vk (y.coeff u) = 1) : ∃ u, vk ((x * y).coeff u) = 1 :=
  Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.exists_valuation_coeff_mul_eq_one hx hy hx1 hy1

noncomputable def twistByVertex {m : ℕ} (t : Fin m → Fin r → kˣ) (s : Fin m) : ModelRing k r c d →ₐ[k] ModelRing k r c d :=
  AddMonoidAlgebra.lift k (ModelRing k r c d) (ExponentMonoid r c d)
    { toFun := fun u => AddMonoidAlgebra.single (Multiplicative.toAdd u)
        (((∏ i, t s i ^ (Multiplicative.toAdd u).1 i : kˣ)) : k)
      map_one' := by rw [AddMonoidAlgebra.one_def]; simp
      map_mul' := fun a b => by
        rw [AddMonoidAlgebra.single_mul_single]; simp [zpow_add, Finset.prod_mul_distrib] }

theorem coeff_twistByVertex {m : ℕ} (t : Fin m → Fin r → kˣ) (s : Fin m) (x : ModelRing k r c d) (u : ExponentMonoid r c d) :
    (twistByVertex t s x).coeff u = ((∏ i, t s i ^ u.1 i : kˣ) : k) * x.coeff u := by
  classical
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add]
  | single w a =>
    rw [twistByVertex, AddMonoidAlgebra.lift_single]
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, AddMonoidAlgebra.coeff_smul,
      AddMonoidAlgebra.coeff_single, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
    by_cases h : w = u
    · subst h; simp; ring
    · simp [h]

theorem valuation_coeff_le_one_of_isIntegral {z : ModelRing k r c d}
    (hz : IsIntegral (coeffSubalgebra (allOnesVertex (k := k) r) : Subalgebra vk.integer (ModelRing k r c d)) z) : ∀ u, vk (z.coeff u) ≤ 1 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨u1, hu1⟩ := hcon
  have hne : z.coeff.support.Nonempty := ⟨u1, Finsupp.mem_support_iff.2 fun h => by
    rw [h, map_zero] at hu1; exact not_lt_of_ge zero_le hu1⟩
  obtain ⟨u0, hu0s, hu0⟩ := Finset.exists_max_image _ (fun u => vk (z.coeff u)) hne
  have hbig : 1 < vk (z.coeff u0) :=
    lt_of_lt_of_le hu1 (hu0 u1 (Finsupp.mem_support_iff.2 fun h => by
      rw [h, map_zero] at hu1; exact not_lt_of_ge zero_le hu1))
  have hz0 : z.coeff u0 ≠ 0 := Finsupp.mem_support_iff.1 hu0s
  obtain ⟨cc, hcc⟩ : ∃ cc : k, cc = (z.coeff u0)⁻¹ := ⟨_, rfl⟩
  have hvc : vk cc < 1 := by
    rw [hcc, map_inv₀]; exact inv_lt_one_of_one_lt₀ hbig
  obtain ⟨w, hw⟩ : ∃ w : ModelRing k r c d, w = cc • z := ⟨_, rfl⟩
  have hcw : ∀ u, w.coeff u = cc * z.coeff u := fun u => by
    rw [hw, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
  have hwO : ∀ u, vk (w.coeff u) ≤ 1 := by
    intro u
    rw [hcw, map_mul, hcc, map_inv₀]
    by_cases hu : u ∈ z.coeff.support
    · rw [inv_mul_le_iff₀ (lt_trans zero_lt_one hbig), mul_one]; exact hu0 u hu
    · rw [Finsupp.notMem_support_iff.1 hu, map_zero, mul_zero]; exact zero_le
  have hw1 : vk (w.coeff u0) = 1 := by rw [hcw, hcc, inv_mul_cancel₀ hz0, map_one]
  have hwB : w ∈ (coeffSubalgebra (allOnesVertex (k := k) r) : Subalgebra vk.integer (ModelRing k r c d)) := mem_coeffSubalgebra_allOnesVertex_iff.2 hwO
  have hpow : ∀ n : ℕ, ∃ u, vk ((w ^ n).coeff u) = 1 := by
    intro n
    induction n with
    | zero => exact ⟨0, by rw [pow_zero, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
        Finsupp.single_eq_same, map_one]⟩
    | succ n ih => rw [pow_succ]; exact exists_valuation_coeff_mul_eq_one (mem_coeffSubalgebra_allOnesVertex_iff.1 (Subalgebra.pow_mem _ hwB n)) hwO ih ⟨u0, hw1⟩
  obtain ⟨p, hp, hpz⟩ := hz
  obtain ⟨n, hn⟩ : ∃ n, n = p.natDegree := ⟨_, rfl⟩
  have h1 : cc ^ n • (p.coeff n • z ^ n) = w ^ n := by
    rw [hn, hp.coeff_natDegree, one_smul, ← hn, hw, smul_pow]
  have h2 : ∀ i ∈ Finset.range n, cc ^ n • (p.coeff i • z ^ i) =
      cc ^ (n - i) • ((p.coeff i : ModelRing k r c d) * w ^ i) := by
    intro i hi
    have hi' : i ≤ n := (Finset.mem_range.1 hi).le
    rw [hw, smul_pow, Algebra.smul_def (p.coeff i), show algebraMap _ (ModelRing k r c d) (p.coeff i) = (p.coeff i : ModelRing k r c d) from rfl,
      mul_smul_comm, smul_smul, ← pow_add, Nat.sub_add_cancel hi']
  have hexp : cc ^ n • Polynomial.aeval z p = w ^ n +
      ∑ i ∈ Finset.range n, cc ^ (n - i) • ((p.coeff i : ModelRing k r c d) * w ^ i) := by
    rw [Polynomial.aeval_eq_sum_range, ← hn, Finset.sum_range_succ, smul_add, Finset.smul_sum,
      Finset.sum_congr rfl h2, h1, add_comm]
  have hzero : w ^ n = -∑ i ∈ Finset.range n, cc ^ (n - i) • ((p.coeff i : ModelRing k r c d) * w ^ i) := by
    rw [Polynomial.aeval_def] at hexp
    rw [hpz, smul_zero] at hexp
    exact eq_neg_of_add_eq_zero_left hexp.symm
  obtain ⟨u, hu⟩ := hpow n
  have hlt : vk ((w ^ n).coeff u) < 1 := by
    rw [hzero, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, Valuation.map_neg, AddMonoidAlgebra.coeff_sum,
      Finsupp.finsetSum_apply]
    refine Valuation.map_sum_lt _ one_ne_zero fun i hi => ?_
    have hi' : 0 < n - i := Nat.sub_pos_of_lt (Finset.mem_range.1 hi)
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, map_mul]
    have hmem := mem_coeffSubalgebra_allOnesVertex_iff.1 (Subalgebra.mul_mem _ (p.coeff i).2 (Subalgebra.pow_mem _ hwB i)) u
    have hcn : vk (cc ^ (n - i)) < 1 := by rw [map_pow]; exact pow_lt_one₀ zero_le hvc hi'.ne'
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hmem) hcn
  rw [hu] at hlt; exact lt_irrefl _ hlt

theorem mem_coeffSubalgebra_of_isIntegral {m : ℕ} {t : Fin m → Fin r → kˣ} {z : ModelRing k r c d}
    (hz : IsIntegral (coeffSubalgebra t : Subalgebra vk.integer (ModelRing k r c d)) z) : z ∈ (coeffSubalgebra t : Subalgebra vk.integer (ModelRing k r c d)) := by
  intro u s
  let f : (coeffSubalgebra t : Subalgebra vk.integer (ModelRing k r c d)) →+* (coeffSubalgebra (allOnesVertex (k := k) r) : Subalgebra vk.integer (ModelRing k r c d)) :=
    (twistByVertex t s : ModelRing k r c d →ₐ[k] ModelRing k r c d).toRingHom.restrict _ _ (fun y hy => by
      refine mem_coeffSubalgebra_allOnesVertex_iff.2 fun u' => ?_
      show vk ((twistByVertex t s y).coeff u') ≤ 1
      rw [coeff_twistByVertex, mul_comm]; exact hy u' s)
  have hi : IsIntegral (coeffSubalgebra (allOnesVertex (k := k) r) : Subalgebra vk.integer (ModelRing k r c d)) (twistByVertex t s z) :=
    IsIntegral.map_of_comp_eq f (twistByVertex t s : ModelRing k r c d →ₐ[k] ModelRing k r c d).toRingHom (by ext; rfl) hz
  have := valuation_coeff_le_one_of_isIntegral hi u
  rw [coeff_twistByVertex, mul_comm] at this
  exact this

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.HomogeneousComponents
