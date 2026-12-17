import Desingularization.MathlibCompat.PolynomialCoefficients
import Foliation.Curves.Local.Derivations.LocalDerivationStatements
import Foliation.Curves.Local.Derivations.AlgebraicIntegersInHenselian
import Foliation.Algebra.OstrowskiAlgClosedStatement
import Foliation.Algebra.KurschakStatement

open Polynomial IsLocalRing

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]

section

theorem mem_of_isAlgebraic_of_isAlgClosed' {L : Type*} [Field L] [Algebra L Ω] (E : IntermediateField L Ω)
    [IsAlgClosed E] {x : Ω} (hx : IsAlgebraic E x) : x ∈ E := by
  have hdeg := IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible hx.isIntegral)
  obtain ⟨y, hy⟩ := minpoly.mem_range_of_degree_eq_one E x hdeg
  rw [← hy]; exact y.2

end

open Derivations in
theorem integersOfAlgClosureEqHenselizationIn (K : IntermediateField k Ω) (hOst : Algebra.AlgClosedOfHenselianDivisibleAlgClosedResidue.{u, 0})
    (hHC : Algebra.UnitBallHenselianOfComplete.{u}) (_h : IsStandardSetup K) : IntegersOfAlgClosureEqHenselizationIn K := by
  intro hK F' hdiv hres
  have : CharZero k := hK.1
  have : IsUltrametricDist Ω := hK.2.1
  have hS := hK.2.2
  have : IsAlgClosed Ω := hS.isAlgClosed
  have : CompleteSpace Ω := hS.completeSpace
  have hk : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1 := hS.norm_algebraMap_eq_one
  have hmemAlg : ∀ x : Ω, x ∈ relAlgClosure F' ↔ IsAlgebraic F' x := by
    intro x
    rw [relAlgClosure, IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]

  let C0 : Subfield Ω := F'.toSubfield.topologicalClosure
  let C : IntermediateField F' Ω :=
    { C0 with algebraMap_mem' := fun x => Subfield.le_topologicalClosure _ x.2 }
  have hmemC : ∀ x : Ω, x ∈ C ↔ x ∈ closure (F' : Set Ω) := fun x => Iff.rfl
  have hFC : ∀ x ∈ F', x ∈ C := fun x hx => (hmemC x).mpr (subset_closure hx)
  have happr : ∀ x ∈ C, ∀ ε : ℝ, 0 < ε → ∃ b ∈ F', ‖x - b‖ < ε := by
    intro x hx ε hε
    obtain ⟨b, hb, hd⟩ := Metric.mem_closure_iff.mp ((hmemC x).mp hx) ε hε
    exact ⟨b, hb, by rwa [dist_eq_norm] at hd⟩
  have hvalC : ∀ x ∈ C, x ≠ 0 → ∃ f ∈ F', f ≠ 0 ∧ ‖f‖ = ‖x‖ := by
    intro x hx hx0
    obtain ⟨f, hf, hxf⟩ := happr x hx ‖x‖ (norm_pos_iff.mpr hx0)
    have e : ‖f‖ = ‖x‖ := by
      have : f = x - (x - f) := by ring
      rw [this]; exact ultrametric_norm_sub_eq_left hxf
    refine ⟨f, hf, ?_, e⟩
    intro h0; rw [h0, norm_zero] at e; exact hx0 (norm_eq_zero.mp e.symm)
  have : CompleteSpace C :=
    (Subfield.isClosed_topologicalClosure F'.toSubfield).completeSpace_coe
  have hhens := hHC C

  have hchar : CharZero (ResidueField (NormedField.valuation (K := C)).valuationSubring) := by
    refine charZero_of_inj_zero fun n hn => ?_
    by_contra hn0
    rw [← _root_.map_natCast (residue _), residue_eq_zero_iff, Algebra.mem_maximalIdeal_normLeOneValuationSubring_iff] at hn
    have e : ‖(((n : (Algebra.normLeOneValuationSubring C)) : C) : Ω)‖ = 1 := by
      have : (((n : (Algebra.normLeOneValuationSubring C)) : C) : Ω) = algebraMap k Ω (n : k) := by simp
      rw [this]; exact hk _ (by exact_mod_cast hn0)
    exact absurd (e ▸ hn : (1 : ℝ) < 1) (lt_irrefl _)

  have hlift : ∀ y : ResidueField (Algebra.normLeOneValuationSubring C), ∃ x : Algebra.normLeOneValuationSubring C,
      (((x : C) : Ω) ∈ F') ∧ residue _ x = y := by
    intro y
    obtain ⟨x0, rfl⟩ := residue_surjective y
    obtain ⟨f, hf, hxf⟩ := happr ((x0 : C) : Ω) (x0 : C).2 1 one_pos
    have hf1 : ‖f‖ ≤ 1 := by
      have : f = ((x0 : C) : Ω) - (((x0 : C) : Ω) - f) := by ring
      rw [this]; exact ultrametric_norm_sub_le_one (Algebra.norm_le_one_of_normLeOneValuationSubring x0) hxf.le
    let x : Algebra.normLeOneValuationSubring C := ⟨⟨f, hFC f hf⟩, (Algebra.mem_normLeOneValuationSubring_iff _).mpr hf1⟩
    refine ⟨x, hf, ?_⟩
    show Ideal.Quotient.mk _ x = Ideal.Quotient.mk _ x0
    rw [Ideal.Quotient.eq, Algebra.mem_maximalIdeal_normLeOneValuationSubring_iff]
    show ‖f - ((x0 : C) : Ω)‖ < 1
    rwa [norm_sub_rev]
  have hresC : IsAlgClosed (ResidueField (Algebra.normLeOneValuationSubring C)) := by
    apply IsAlgClosed.of_exists_root
    intro p hpm hpirr
    classical
    have hg0 : ∃ g : ResidueField (Algebra.normLeOneValuationSubring C) → Algebra.normLeOneValuationSubring C,
        g 0 = 0 ∧ g 1 = 1 ∧ ∀ y, (((g y : C) : Ω) ∈ F') ∧ residue _ (g y) = y := by
      choose g₀ hg₀F hg₀ using hlift
      refine ⟨fun y => if y = 0 then 0 else if y = 1 then 1 else g₀ y, by simp, by simp, ?_⟩
      intro y
      by_cases h0 : y = 0
      · simp [h0]
      · by_cases h1 : y = 1
        · simp [h1]
        · simp only [h0, h1, if_false]; exact ⟨hg₀F y, hg₀ y⟩
    obtain ⟨g, hg0, hg1, hg⟩ := hg0
    let Pv : Polynomial (Algebra.normLeOneValuationSubring C) :=
      ∑ i ∈ Finset.range (p.natDegree + 1), monomial i (g (p.coeff i))
    have hPvc : ∀ i, Pv.coeff i = g (p.coeff i) := fun i => by
      simp only [Pv, finsetSum_coeff, Polynomial.coeff_monomial_apply, Finset.sum_ite_eq', Finset.mem_range]
      split_ifs with hi
      · rfl
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), hg0]
    have hPvmon : Pv.Monic := by
      apply monic_of_natDegree_le_of_coeff_eq_one p.natDegree
      · rw [natDegree_le_iff_coeff_eq_zero]
        intro i hi
        rw [hPvc, coeff_eq_zero_of_natDegree_lt hi, hg0]
      · rw [hPvc, hpm.coeff_natDegree, hg1]
    have hPvmap : Pv.map (residue _) = p := by
      ext i; rw [coeff_map, hPvc, (hg _).2]
    let φ : Algebra.normLeOneValuationSubring C →+* Ω := (algebraMap C Ω).comp (Algebra.normLeOneValuationSubring C).subtype
    have hdeg : 0 < (Pv.map φ).natDegree := by
      rw [hPvmon.natDegree_map]
      exact lt_of_lt_of_le hpirr.natDegree_pos (hPvmap ▸ natDegree_map_le)
    obtain ⟨b, ⟨hbF, hb1⟩, hbP⟩ := hres (Pv.map φ) (hPvmon.map φ) hdeg (fun i => by
      rw [coeff_map, hPvc]
      exact ⟨(hg _).1, (Algebra.norm_le_one_of_normLeOneValuationSubring (g (p.coeff i)) : _)⟩)
    let bV : Algebra.normLeOneValuationSubring C := ⟨⟨b, hFC b hbF⟩, (Algebra.mem_normLeOneValuationSubring_iff _).mpr hb1⟩
    refine ⟨residue _ bV, ?_⟩
    rw [← hPvmap, eval_map, eval₂_at_apply, residue_eq_zero_iff, Algebra.mem_maximalIdeal_normLeOneValuationSubring_iff]
    have : (Pv.map φ).eval b = φ (Pv.eval bV) := by
      rw [eval_map]; exact eval₂_at_apply φ bV
    rw [this] at hbP
    exact hbP

  have hdivC : ∀ x : C, x ≠ 0 → ∀ n : ℕ, 0 < n →
      ∃ y : C, NormedField.valuation y ^ n = NormedField.valuation x := by
    intro x hx0 n hn
    have hx0' : (x : Ω) ≠ 0 := fun h => hx0 (Subtype.ext h)
    obtain ⟨f, hfF, hf0, hfn⟩ := hvalC x x.2 hx0'
    obtain ⟨b, hbF, hb0, hbn⟩ := hdiv f hfF hf0 n hn
    refine ⟨⟨b, hFC b hbF⟩, ?_⟩
    rw [NormedField.valuation_apply, NormedField.valuation_apply]
    apply NNReal.eq
    simp only [NNReal.coe_pow, coe_nnnorm]
    show ‖b‖ ^ n = ‖(x : Ω)‖
    rw [← hfn]
    have hbpos : 0 < ‖b‖ := norm_pos_iff.mpr hb0
    have hfpos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
    simp only [addValReal] at hbn
    have hlog : Real.log (‖b‖ ^ n) = Real.log ‖f‖ := by
      rw [Real.log_pow]; linarith
    exact Real.log_injOn_pos (Set.mem_Ioi.mpr (pow_pos hbpos n)) (Set.mem_Ioi.mpr hfpos) hlog
  have hCac : IsAlgClosed C := hOst C NNReal NormedField.valuation hhens hchar hresC hdivC
  have happ : ∀ x : Ω, IsAlgebraic F' x → ∀ ε : ℝ, 0 < ε → ∃ b ∈ F', ‖x - b‖ < ε :=
    fun x hx => happr x (mem_of_isAlgebraic_of_isAlgClosed' C (hx.tower_top C))

  let O : Subalgebra k Ω :=
    { (Algebra.normLeOneValuationSubring Ω).toSubring.toSubsemiring with
      algebraMap_mem' := fun c => by
        show algebraMap k Ω c ∈ Algebra.normLeOneValuationSubring Ω
        rw [Algebra.mem_normLeOneValuationSubring_iff]
        by_cases hc : c = 0
        · simp [hc]
        · exact (hk c hc).le }
  have hmemO : ∀ x : Ω, x ∈ O ↔ ‖x‖ ≤ 1 := fun x => Algebra.mem_normLeOneValuationSubring_iff x
  let A : Subalgebra k Ω := (relAlgClosure F').toSubalgebra ⊓ O
  have hmemA : ∀ x : Ω, x ∈ A ↔ x ∈ relAlgClosure F' ∧ ‖x‖ ≤ 1 := by
    intro x; rw [Algebra.mem_inf, hmemO]; rfl
  have hFA : normLeOneIn F' ⊆ (A : Set Ω) := by
    rintro x ⟨hx, hx1⟩
    exact (hmemA x).mpr ⟨(hmemAlg x).mpr (isAlgebraic_algebraMap (⟨x, hx⟩ : F')), hx1⟩
  have hAH : IsDominatedHenselianSubring A := by
    refine ⟨⟨fun h hh => ((hmemA h).mp hh).2, fun h hh h1 => ?_⟩, ?_⟩
    · rw [hmemA] at hh ⊢
      exact ⟨inv_mem hh.1, by rw [norm_inv, h1, inv_one]⟩
    · intro P hPm hPc h0 _
      have hPc1 : ∀ i, ‖P.coeff i‖ ≤ 1 := fun i => ((hmemA _).mp (hPc i)).2
      obtain ⟨η, hη, hηs⟩ := exists_small_root_of_monic_of_norm_coeff_le_one hPm hPc1 h0
      refine ⟨η, (hmemA η).mpr ⟨?_, ?_⟩, hη, hηs⟩
      ·
        rw [hmemAlg]
        have hl : P ∈ lifts (algebraMap (algebraicClosure F' Ω) Ω) := by
          rw [lifts_iff_coeff_lifts]
          intro i
          have hi : P.coeff i ∈ algebraicClosure F' Ω := by
            rw [mem_algebraicClosure_iff, ← hmemAlg]; exact ((hmemA _).mp (hPc i)).1
          exact ⟨⟨_, hi⟩, rfl⟩
        obtain ⟨q, hq, -, hqm⟩ := lifts_and_natDegree_eq_and_monic hl hPm
        have hqalg : IsAlgebraic (algebraicClosure F' Ω) η :=
          ⟨q, hqm.ne_zero, by rw [← eval_map_algebraMap, hq]; exact hη⟩
        exact hqalg.restrictScalars F'
      · exact hηs.le

  ext a
  constructor
  · rintro ⟨haF, ha1⟩
    have haAlg : IsAlgebraic F' a := (hmemAlg a).mp haF
    show a ∈ henselizationIn k (normLeOneIn F')
    rw [henselizationIn, Algebra.mem_sInf]
    rintro H ⟨hCH, hH⟩
    exact mem_henselian_of_isAlgebraic_of_approx hk F' happ haAlg ha1 H hH hCH
  · intro ha
    have hle : henselizationIn k (normLeOneIn F') ≤ A := sInf_le ⟨hFA, hAH⟩
    exact (hmemA a).mp (hle ha)

end Foliation.Curves.Local.Derivations
