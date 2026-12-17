import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.TriangularFiltration
open MvPolynomial Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.TriangularFiltration

variable {m : ℕ} (mo : MonomialOrder (Fin m)) {κ : Type u} [Field κ]

structure EchelonForm {r : ℕ} (G : Fin r → MvPolynomial (Fin m) κ) (π : Fin r → Fin m →₀ ℕ) : Prop where
  piv : ∀ s t, (G s).coeff (π t) = if s = t then 1 else 0
  le : ∀ s, G s ∈ Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.TriangularFiltration.le mo κ (mo.toSyn (π s))

variable {mo}

noncomputable def reduction {r : ℕ} (G : Fin r → MvPolynomial (Fin m) κ) (π : Fin r → Fin m →₀ ℕ)
    (f : MvPolynomial (Fin m) κ) : MvPolynomial (Fin m) κ :=
  f - ∑ s, f.coeff (π s) • G s

theorem coeff_reduction {r : ℕ} {G : Fin r → MvPolynomial (Fin m) κ} {π : Fin r → Fin m →₀ ℕ}
    (h : EchelonForm mo G π) (f : MvPolynomial (Fin m) κ) (t : Fin r) : (reduction G π f).coeff (π t) = 0 := by
  simp [reduction, coeff_sum, h.piv]

theorem sum_mem_span {r : ℕ} (G : Fin r → MvPolynomial (Fin m) κ) (S : Set (MvPolynomial (Fin m) κ))
    (hG : ∀ s, G s ∈ Submodule.span κ S) (c : Fin r → κ) : ∑ s, c s • G s ∈ Submodule.span κ S :=
  Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (hG s)

theorem exists_echelon_of_insert {r : ℕ} {G : Fin r → MvPolynomial (Fin m) κ} {π : Fin r → Fin m →₀ ℕ}
    (h : EchelonForm mo G π) (f : MvPolynomial (Fin m) κ) :
    ∃ (r' : ℕ) (G' : Fin r' → MvPolynomial (Fin m) κ) (π' : Fin r' → Fin m →₀ ℕ), EchelonForm mo G' π' ∧
      Submodule.span κ (Set.range G') = Submodule.span κ (insert f (Set.range G)) := by
  classical
  have hf : f = reduction G π f + ∑ s, f.coeff (π s) • G s := by rw [reduction, sub_add_cancel]
  by_cases hz : reduction G π f = 0
  · refine ⟨r, G, π, h, (Submodule.span_insert_eq_span ?_).symm⟩
    rw [hf, hz, zero_add]
    exact sum_mem_span G _ (fun s => Submodule.subset_span (Set.mem_range_self s)) _
  set δ := mo.degree (reduction G π f) with hδ
  set lc := (reduction G π f).coeff δ with hlc
  have hlc0 : lc ≠ 0 := mo.coeff_degree_ne_zero_iff.2 hz
  set Gn := lc⁻¹ • reduction G π f with hGn
  have hGnδ : Gn.coeff δ = 1 := by rw [hGn, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, ← hlc, inv_mul_cancel₀ hlc0]
  have hGnπ : ∀ t, Gn.coeff (π t) = 0 := fun t => by
    rw [hGn, AddMonoidAlgebra.coeff_smul_apply, coeff_reduction h, smul_zero]
  have hGnle : Gn ∈ le mo κ (mo.toSyn δ) :=
    Submodule.smul_mem _ _ (mem_filtrationLe.2 fun α hα => mo.le_degree hα)
  have hδπ : ∀ t, δ ≠ π t := fun t he => by rw [he, hGnπ t] at hGnδ; exact zero_ne_one hGnδ
  refine ⟨r + 1, Fin.cons Gn (fun s => G s - (G s).coeff δ • Gn), Fin.cons δ π, ⟨?_, ?_⟩, ?_⟩
  · intro s t
    refine Fin.cases ?_ (fun s => ?_) s <;> refine Fin.cases ?_ (fun t => ?_) t
    · simp [hGnδ]
    · simp [hGnπ t, (Fin.succ_ne_zero t).symm]
    · simp [hGnδ, Fin.succ_ne_zero s]
    · simp [hGnπ t, h.piv s t, Fin.succ_inj]
  · intro s
    refine Fin.cases ?_ (fun s => ?_) s
    · simpa using hGnle
    · simp only [Fin.cons_succ]
      by_cases hc : (G s).coeff δ = 0
      · rw [hc, zero_smul, sub_zero]; exact h.le s
      · refine sub_mem (h.le s) (Submodule.smul_mem _ _ (filtrationLe_mono ?_ hGnle))
        exact mem_filtrationLe.1 (h.le s) δ (mem_support_iff.2 hc)
  · have hGs : ∀ s, G s ∈ Submodule.span κ (insert f (Set.range G)) := fun s =>
      Submodule.subset_span (Set.mem_insert_of_mem _ ⟨s, rfl⟩)
    have hGn' : Gn ∈ Submodule.span κ (insert f (Set.range G)) := by
      refine Submodule.smul_mem _ _ (sub_mem (Submodule.subset_span (Set.mem_insert _ _)) ?_)
      exact sum_mem_span G _ hGs _
    apply le_antisymm
    · rw [Submodule.span_le, Set.range_subset_iff]
      intro s; refine Fin.cases ?_ (fun s => ?_) s
      · simpa using hGn'
      · simp only [Fin.cons_succ]; exact sub_mem (hGs s) (Submodule.smul_mem _ _ hGn')
    · have h0 : Gn ∈ Submodule.span κ (Set.range (Fin.cons Gn (fun s => G s - (G s).coeff δ • Gn) :
          Fin (r + 1) → MvPolynomial (Fin m) κ)) := Submodule.subset_span ⟨0, by simp⟩
      have hs : ∀ s, G s ∈ Submodule.span κ (Set.range (Fin.cons Gn (fun s => G s - (G s).coeff δ • Gn) :
          Fin (r + 1) → MvPolynomial (Fin m) κ)) := fun s => by
        have : G s = (G s - (G s).coeff δ • Gn) + (G s).coeff δ • Gn := by rw [sub_add_cancel]
        rw [this]
        refine add_mem (Submodule.subset_span ⟨s.succ, by simp⟩) (Submodule.smul_mem _ _ h0)
      rw [Submodule.span_le, Set.insert_subset_iff]
      refine ⟨?_, Set.range_subset_iff.2 hs⟩
      have e : reduction G π f = lc • Gn := by rw [hGn, smul_smul, mul_inv_cancel₀ hlc0, one_smul]
      show f ∈ _
      rw [hf, e]
      exact add_mem (Submodule.smul_mem _ _ h0) (sum_mem_span G _ hs _)

theorem finite_echelonBasis (S : Finset (MvPolynomial (Fin m) κ)) :
    ∃ (r : ℕ) (G : Fin r → MvPolynomial (Fin m) κ) (π : Fin r → Fin m →₀ ℕ), EchelonForm mo G π ∧
      Submodule.span κ (Set.range G) = Submodule.span κ (S : Set (MvPolynomial (Fin m) κ)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0, Fin.elim0, Fin.elim0, ⟨fun s => s.elim0, fun s => s.elim0⟩, ?_⟩
    rw [Finset.coe_empty, Set.range_eq_empty]
  | insert f S _ ih =>
    obtain ⟨r, G, π, h, hs⟩ := ih
    obtain ⟨r', G', π', h', hs'⟩ := exists_echelon_of_insert h f
    refine ⟨r', G', π', h', ?_⟩
    rw [hs', Finset.coe_insert, Submodule.span_insert, Submodule.span_insert, hs]

theorem exists_echelonBasis (J : Set (MvPolynomial (Fin m) κ)) (hJ : BoundedDegree J) :
    ∃ (r : ℕ) (G : Fin r → MvPolynomial (Fin m) κ) (π : Fin r → Fin m →₀ ℕ), EchelonForm mo G π ∧
      Submodule.span κ (Set.range G) = Submodule.span κ J := by
  classical
  obtain ⟨N, hN⟩ := hJ
  have hle : Submodule.span κ J ≤ restrictTotalDegree (Fin m) κ N :=
    Submodule.span_le.2 fun G hG => (mem_restrictTotalDegree _ _ _).2 (hN G hG)
  have : FiniteDimensional κ (Submodule.span κ J) := Submodule.finiteDimensional_of_le hle
  obtain ⟨S, hS, hSJ⟩ := Submodule.fg_def.1 ((Submodule.fg_iff_finiteDimensional _).2 this)
  obtain ⟨r, G, π, h, hs⟩ := finite_echelonBasis (mo := mo) hS.toFinset
  exact ⟨r, G, π, h, by rw [hs, hS.coe_toFinset, hSJ]⟩

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.TriangularFiltration
