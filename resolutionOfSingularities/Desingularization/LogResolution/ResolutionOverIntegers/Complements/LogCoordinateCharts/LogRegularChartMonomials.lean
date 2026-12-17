import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.DefiningForms
import Mathlib.RingTheory.RegularLocalRing.Defs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ChartMonomial
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K]

theorem isUnitIn_coe_iff {R : Subalgebra Λ K} (x : R) : IsUnitIn R (x : K) ↔ IsUnit x := by
  constructor
  · rintro ⟨-, h0, hi⟩
    exact isUnit_iff_exists_inv.2 ⟨⟨_, hi⟩, Subtype.ext (mul_inv_cancel₀ h0)⟩
  · rintro ⟨u, rfl⟩
    have h1 : ((u : R) : K) * (((u⁻¹ : Rˣ) : R) : K) = 1 := by
      rw [← Subalgebra.coe_mul, u.mul_inv, Subalgebra.coe_one]
    refine ⟨(u : R).2, left_ne_zero_of_mul_eq_one h1, ?_⟩
    rw [inv_eq_of_mul_eq_one_right h1]
    exact ((u⁻¹ : Rˣ) : R).2

theorem isLocalRing_of_isLocalSubalgebra {R : Subalgebra Λ K} (h : IsLocalSubalgebra R) : IsLocalRing R :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => by
    rcases h a a.2 with h1 | h1
    · exact Or.inl ((isUnitIn_coe_iff a).1 h1)
    · right
      rw [← isUnitIn_coe_iff]
      simpa using h1

theorem coe_mem_spanIn_image_iff {R : Subalgebra Λ K} (T : Set R) (x : R) :
    (x : K) ∈ spanIn R (((↑) : R → K) '' T) ↔ x ∈ Ideal.span T := by
  unfold spanIn
  have : (((↑) : R → K) '' T : Set K) = (Algebra.linearMap R K) '' T := rfl
  rw [this, Submodule.span_image, SetLike.mem_coe, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, hxy⟩
    have : y = x := Subtype.ext hxy
    subst this
    exact hy
  · intro hx
    exact ⟨x, hx, rfl⟩

noncomputable def chartMonomial {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : K := ((∏ i, e i ^ a i : Kˣ) : K)

theorem chartMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : chartMonomial e (a + b) = chartMonomial e a * chartMonomial e b := by
  unfold chartMonomial
  rw [← Units.val_mul, ← Finset.prod_mul_distrib]
  congr 2
  funext i
  rw [Pi.add_apply, zpow_add]

theorem chartMonomial_nsmul {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) (n : ℕ) : chartMonomial e (n • a) = chartMonomial e a ^ n := by
  induction n with
  | zero => simp [chartMonomial]
  | succ n ih => rw [succ_nsmul, chartMonomial_add, ih, pow_succ]

theorem chartMonomial_ne_zero {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : chartMonomial e a ≠ 0 := Units.ne_zero _

theorem nonUnitsIn_eq_spanIn_range_parameters_of_one_mem {R : Subalgebra Λ K} {πR : Set K} (h1 : (1 : K) ∈ πR) (C : LogCoordinates R πR) :
    nonUnitsIn R = spanIn R (Set.range C.y) := by
  obtain ⟨a₀, ha₀, hsub, hrad⟩ := C.bdry
  have h1rad : (1 : K) ∈ radicalIn R πR :=
    ⟨R.one_mem, 1, by simp only [pow_one, spanIn]; exact Submodule.subset_span h1⟩
  rw [hrad] at h1rad
  obtain ⟨-, n, hn⟩ := h1rad
  rw [one_pow] at hn
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hn
  have hr' : (r : K) * chartMonomial C.e a₀ = 1 := hr
  have hempty : {f | ∃ a ∈ C.Q, a ≠ 0 ∧ f = ((∏ i, C.e i ^ a i : Kˣ) : K)} = (∅ : Set K) := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨a, ha, ha0, rfl⟩
    have hf : ((∏ i, C.e i ^ a i : Kˣ) : K) ∈ nonUnitsIn R := by
      rw [C.maxl]
      exact Submodule.subset_span (Or.inl ⟨a, ha, ha0, rfl⟩)
    apply hf.2
    obtain ⟨m, hm⟩ := hsub a ha
    have hmul : chartMonomial C.e a * chartMonomial C.e (m • a₀ - a) = chartMonomial C.e a₀ ^ m := by
      rw [← chartMonomial_add, ← chartMonomial_nsmul, add_sub_cancel]
    have hinv : (chartMonomial C.e a)⁻¹ = chartMonomial C.e (m • a₀ - a) * (r : K) ^ m := by
      rw [inv_eq_of_mul_eq_one_right]
      rw [← mul_assoc, hmul, ← mul_pow, mul_comm, hr', one_pow]
    refine ⟨C.mem a ha, chartMonomial_ne_zero _ _, ?_⟩
    change (chartMonomial C.e a)⁻¹ ∈ R
    rw [hinv]
    exact R.mul_mem (C.mem _ hm) (R.pow_mem r.2 _)
  rw [C.maxl, hempty, Set.empty_union]

theorem isRegularLocalRing_of_isLogRegular_of_one_mem (hb : ChartAxioms Λ) [FaithfulSMul Λ K] {R : Subalgebra Λ K} (hpt : IsChartPoint R) {π : IdealSheaf Λ K}
    (h1 : (1 : K) ∈ π R) (hg : IsLogRegular π R) : IsRegularLocalRing R := by
  obtain ⟨C⟩ := hg
  have hP := hb.pt hpt
  haveI := isLocalRing_of_isLocalSubalgebra hP.1
  have : IsNoetherianRing R := hP.2.2.2.1
  let y' : Fin C.c → R := fun i => ⟨C.y i, C.yR i⟩
  have hmax : IsLocalRing.maximalIdeal R = Ideal.span (Set.range y') := by
    ext x
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← coe_mem_spanIn_image_iff, ← isUnitIn_coe_iff,
      ← Set.range_comp]
    have : ((↑) ∘ y' : Fin C.c → K) = C.y := rfl
    rw [this, ← nonUnitsIn_eq_spanIn_range_parameters_of_one_mem h1 C]
    exact ⟨fun h => ⟨x.2, h⟩, fun h => h.2⟩
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [C.dim, hmax]
  have h2 : (Ideal.span (Set.range y')).spanFinrank ≤ C.r + C.c := by
    refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range _)).trans ?_
    rw [← Set.image_univ]
    refine (Set.ncard_image_le Set.finite_univ).trans ?_
    simp
  exact_mod_cast h2

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ChartMonomial
