import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.CenterIdealOffBoundary
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.Dilatation

section
variable {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem span_span_of_le {R R' : Subalgebra vk.integer K} (h : R ≤ R') (T : Set K) :
    Submodule.span R' ((Submodule.span R T : Submodule R K) : Set K) = Submodule.span R' T :=
  le_antisymm (Submodule.span_le.2 (span_subset_span_of_le h T)) (Submodule.span_mono Submodule.subset_span)

theorem mem_span_pow_of_le {R R' : Subalgebra vk.integer K} (h : R ≤ R') (T : Set K) (n : ℕ) {x : K}
    (hx : x ∈ (Submodule.span R T) ^ n) : x ∈ (Submodule.span R' T) ^ n := by
  rw [Submodule.span_pow] at hx ⊢
  exact span_subset_span_of_le h _ hx

theorem mem_of_mem_span_pow_of_subset {R : Subalgebra vk.integer K} {T : Set K} (hT : T ⊆ R) (n : ℕ) {x : K}
    (hx : x ∈ (Submodule.span R T) ^ n) : x ∈ R := by
  have h1 : Submodule.span R T ≤ 1 :=
    Submodule.span_le.2 fun y hy => Submodule.mem_one.2 ⟨⟨y, hT hy⟩, rfl⟩
  obtain ⟨y, rfl⟩ := Submodule.mem_one.1 (pow_le_one' h1 n hx)
  exact y.2

theorem div_mem_of_mem_span_of_forall_div_mem {R O : Subalgebra vk.integer K} (hR : R ≤ O) {T : Set K} {j : K}
    (hT : ∀ f ∈ T, f / j ∈ O) {m : K}
    (hm : m ∈ Submodule.span R T) : m / j ∈ O := by
  induction hm using Submodule.span_induction with
  | mem f hf => exact hT f hf
  | zero => simp
  | add a b _ _ ha hb => rw [add_div]; exact add_mem ha hb
  | smul r a _ ha =>
    have e : r • a / j = (r : K) * (a / j) := by
      change (r : K) * a / j = _
      rw [mul_div_assoc]
    rw [e]
    exact mul_mem (hR r.2) ha

theorem div_pow_mem_of_mem_span_pow {R O : Subalgebra vk.integer K} (hR : R ≤ O) {T : Set K} {j : K}
    (hT : ∀ f ∈ T, f / j ∈ O) (n : ℕ) {x : K}
    (hx : x ∈ (Submodule.span R T) ^ n) : x / j ^ n ∈ O := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r => simpa using hR r.2
  | add x y i _ _ hx hy => rw [add_div]; exact add_mem hx hy
  | mem_mul m hm i x _ hx =>
    rw [pow_succ', ← div_mul_div_comm]
    exact mul_mem (div_mem_of_mem_span_of_forall_div_mem hR hT hm) hx
end

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K}

theorem dilatationSumIdeal_subset_of_generators_subset (J0 I : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (e Lc : ℕ) (R : Subalgebra L.valuation.integer L.FormField)
    (Z : Set L.FormField)
    (hZ : ∀ T ⊆ Z, span R T ⊆ Z) (hs : List (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField × ℕ))
    (h1 : ∀ h ∈ hs, idealMul h.1 (idealPow J0 (Lc - 4 * e * h.2)) R ⊆ Z)
    (h2 : idealMul (idealPow J0 (Lc - 2 * e)) I R ⊆ Z) (h3 : idealPow J0 Lc R ⊆ Z) :
    dilatationSumIdeal J0 I e Lc hs R ⊆ Z := by
  induction hs with
  | nil => exact hZ _ (Set.union_subset h2 h3)
  | cons h t ih =>
    exact hZ _ (Set.union_subset (h1 h (List.mem_cons_self ..))
      (ih fun x hx => h1 x (List.mem_cons_of_mem _ hx)))

theorem listIdeal_mul_idealPow_subset_dilatationSumIdeal (J0 I : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (e Lc : ℕ) (R : Subalgebra L.valuation.integer L.FormField)
    (hs : List (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField × ℕ)) :
    ∀ h ∈ hs, idealMul h.1 (idealPow J0 (Lc - 4 * e * h.2)) R ⊆ dilatationSumIdeal J0 I e Lc hs R := by
  induction hs with
  | nil => intro h hh; simp at hh
  | cons h t ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact fun y hy => Submodule.subset_span (Or.inl hy)
    · exact fun y hy => Submodule.subset_span (Or.inr (ih x hx hy))

theorem idealPow_mul_subset_dilatationSumIdeal (J0 I : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (e Lc : ℕ) (R : Subalgebra L.valuation.integer L.FormField)
    (hs : List (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField × ℕ)) :
    idealMul (idealPow J0 (Lc - 2 * e)) I R ⊆ dilatationSumIdeal J0 I e Lc hs R := by
  induction hs with
  | nil => exact fun y hy => Submodule.subset_span (Or.inl hy)
  | cons h t ih => exact fun y hy => Submodule.subset_span (Or.inr (ih hy))
end

theorem le_foldr_max_of_mem {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons b t ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem numGenerators_pos {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K} {D : MonomialData L}
    {ξ : Subalgebra L.valuation.integer L.FormField} (hD : D.IsAdmissible ξ)
    (hv : IsInClosedFiber L ξ) : 0 < D.l := by
  by_contra h0
  have hl : D.l = 0 := by omega
  have hpi : L.uniformizerForm ≠ 0 := by
    unfold FunctionFieldFormOver.uniformizerForm
    rw [map_ne_zero_iff _ (algebraMap L.E L.FormField).injective]
    exact fun h => L.ne (congrArg Subtype.val h)
  have hmono : L.uniformizerForm ∈ monomialsAtPoint L ξ := by
    refine ⟨hv.1, hpi, fun f hf => ⟨?_, 1, by rw [pow_one]; exact hf⟩⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hf
    rw [Subalgebra.smul_def]
    exact mul_mem c.2 hv.1
  obtain ⟨q, hq⟩ := hD.lift _ hmono
  have hne : D.monomial q ≠ 0 := fun h => hq.2.1 (by rw [h, div_zero])
  have hmem : D.monomial q ∈ ξ := by
    have e : D.monomial q = L.uniformizerForm * (L.uniformizerForm / D.monomial q)⁻¹ := by field_simp
    rw [e]
    exact mul_mem hv.1 hq.2.2
  have hq0 : q = 0 := by
    have := hD.gen q hmem
    have hr : Set.range D.q = ∅ := by
      apply Set.range_eq_empty_iff.2
      rw [hl]
      infer_instance
    rw [hr, AddSubmonoid.closure_empty] at this
    exact (AddSubmonoid.mem_bot).1 this
  subst hq0
  have e1 : D.monomial 0 = 1 := by simp [MonomialData.monomial, laurentMonomial]
  rw [e1, div_one] at hq
  exact hv.2 hq

end Desingularization.SemistableReduction.LevelIdeals.Dilatation
