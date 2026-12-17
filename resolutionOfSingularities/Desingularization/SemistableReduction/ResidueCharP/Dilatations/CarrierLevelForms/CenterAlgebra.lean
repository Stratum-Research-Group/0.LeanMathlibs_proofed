import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.BlowupPointLocalSubalgebra
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.GroundResidueMap
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Submodule

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.Dilatation

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem mem_imageSubalgebra_iff {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K} {ξ : Subalgebra L.valuation.integer L.FormField} {K' : Type u} [Field K'] [Algebra kk K']
    {ρ : ξ →+* K'} (hρ : IsResidueMap L ξ ρ) {B : Subalgebra L.valuation.integer L.FormField} {z : K'} : z ∈ imageSubalgebra ρ B ↔ ∃ f : ξ, (f : L.FormField) ∈ B ∧ ρ f = z := by
  constructor
  · intro hz
    induction hz using Algebra.adjoin_induction with
    | mem x hx => exact hx
    | algebraMap t =>
      obtain ⟨c, rfl⟩ := DiscreteSubfield.residueMap_surjective L.toDiscreteSubfieldOver t
      exact ⟨algebraMap L.valuation.integer ξ c, B.algebraMap_mem c, hρ.compat c⟩
    | add x y _ _ hx hy =>
      obtain ⟨f, hf, rfl⟩ := hx
      obtain ⟨f', hf', rfl⟩ := hy
      exact ⟨f + f', add_mem hf hf', RingHom.map_add _ _ _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨f, hf, rfl⟩ := hx
      obtain ⟨f', hf', rfl⟩ := hy
      exact ⟨f * f', mul_mem hf hf', map_mul _ _ _⟩
  · intro h; exact Algebra.subset_adjoin h

variable {X : DilatationContext g}

theorem DilatationContext.IsLiftOf.mul {f f' : X.L.FormField} {z z' : X.K'} (h : X.IsLiftOf f z) (h' : X.IsLiftOf f' z') : X.IsLiftOf (f * f') (z * z') := by
  obtain ⟨a, rfl⟩ := h; obtain ⟨b, rfl⟩ := h'
  exact ⟨mul_mem a b, by rw [← map_mul]; rfl⟩

theorem DilatationContext.IsLiftOf.one (X : DilatationContext g) : X.IsLiftOf 1 1 := ⟨one_mem _, map_one X.ρ⟩

theorem DilatationContext.IsLiftOf.pow {f : X.L.FormField} {z : X.K'} (h : X.IsLiftOf f z) : ∀ n : ℕ, X.IsLiftOf (f ^ n) (z ^ n)
  | 0 => by rw [pow_zero, pow_zero]; exact DilatationContext.IsLiftOf.one X
  | n + 1 => by rw [pow_succ, pow_succ]; exact (DilatationContext.IsLiftOf.pow h n).mul h

theorem DilatationContext.IsLiftOf.prod {ι : Type} (s : Finset ι) {f : ι → X.L.FormField} {z : ι → X.K'} (h : ∀ i ∈ s, X.IsLiftOf (f i) (z i)) : X.IsLiftOf (∏ i ∈ s, f i) (∏ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using DilatationContext.IsLiftOf.one X
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem DilatationContext.IsLiftOf.sub_mem_nonunits (hρ : IsResidueMap X.L X.ξ X.ρ) {f f' : X.L.FormField} {z : X.K'} (h : X.IsLiftOf f z) (h' : X.IsLiftOf f' z) : f - f' ∈ nonunitsIn X.ξ := by
  obtain ⟨a, ha⟩ := h; obtain ⟨b, hb⟩ := h'
  have : X.ρ (⟨f, a⟩ - ⟨f', b⟩) = 0 := by rw [RingHom.map_sub, ha, hb, sub_self]
  exact (hρ.ker _).1 this

theorem DilatationContext.IsLiftOf.of_sub_mem_nonunits (hρ : IsResidueMap X.L X.ξ X.ρ) {f f' : X.L.FormField} {z : X.K'} (h : X.IsLiftOf f z) (hm : f - f' ∈ nonunitsIn X.ξ) : X.IsLiftOf f' z := by
  obtain ⟨a, ha⟩ := h
  have b : f' ∈ X.ξ := by
    have := sub_mem a hm.1
    rwa [sub_sub_cancel] at this
  refine ⟨b, ?_⟩
  have : X.ρ (⟨f, a⟩ - ⟨f', b⟩) = 0 := (hρ.ker _).2 hm
  rw [RingHom.map_sub, ha, sub_eq_zero] at this
  exact this.symm

theorem DilatationContext.IsLiftOf.ne_zero {f : X.L.FormField} {z : X.K'} (h : X.IsLiftOf f z) (hz : z ≠ 0) : f ≠ 0 := by
  rintro rfl
  obtain ⟨a, ha⟩ := h
  exact hz (by rw [← ha]; exact map_zero X.ρ)

theorem exists_lift_mem_centerDilatedAlgebra_of_mem_residueImage (hρ : IsResidueMap X.L X.ξ X.ρ) {P : LocalData X} {z : X.K'} (hz : z ∈ P.residueImage) : ∃ b ∈ P.centerDilatedAlgebra, X.IsLiftOf b z := by
  obtain ⟨f, hf, rfl⟩ := (mem_imageSubalgebra_iff hρ).1 hz
  exact ⟨f, hf, f.2, rfl⟩

section
variable {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]
variable {R : Subalgebra vk.integer K} {J0 I 𝔥 : Set K} {j : K} {e c t : ℕ}

theorem div_pow_mem_span_of_mem_span_mul (hjR : j ∈ R) (hj0 : j ≠ 0) (hc : c + t ≤ 2 * e) {b : K} (hb : b ∈ Submodule.span R {f | ∃ i ∈ I, ∃ H ∈ 𝔥, f = i * H}) :
    b / j ^ (c + t) ∈ Submodule.span (adjoinSet R ((fun f => f / j) '' J0)) {f | ∃ p ∈ (fun f => f / j ^ (2 * e)) '' I, ∃ H ∈ 𝔥, f = p * H} := by
  induction hb using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, H, hH, rfl⟩ := hx
    have : i * H / j ^ (c + t) = j ^ (2 * e - (c + t)) * ((i / j ^ (2 * e)) * H) := by
      obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hc
      rw [hu, Nat.add_sub_cancel_left, pow_add]; field_simp
      try ring
    rw [this]
    exact mul_mem_span (pow_mem (le_adjoin _ _ hjR) _) (subset_span ⟨_, ⟨i, hi, rfl⟩, H, hH, rfl⟩)
  | zero => rw [zero_div]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [add_div]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    have : (r • x) / j ^ (c + t) = (r : K) * (x / j ^ (c + t)) := by rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]
    rw [this]; exact mul_mem_span (le_adjoin _ _ r.2) hx

theorem div_pow_add_mem_span_of_mem_pow_mul_span (hjR : j ∈ R) (hj0 : j ≠ 0) (hc : c + t ≤ 2 * e) {n : ℕ} {y : K}
    (hy : y ∈ Submodule.span R {f | ∃ a ∈ ((Submodule.span R J0) ^ n : Submodule R K), ∃ b ∈ Submodule.span R {f | ∃ i ∈ I, ∃ H ∈ 𝔥, f = i * H}, f = a * b}) :
    y / j ^ (n + (c + t)) ∈ Submodule.span (adjoinSet R ((fun f => f / j) '' J0)) {f | ∃ p ∈ (fun f => f / j ^ (2 * e)) '' I, ∃ H ∈ 𝔥, f = p * H} := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    rw [pow_add, mul_div_mul_comm]
    exact mul_mem_span (div_pow_mem_adjoinSet_of_mem_span_pow n a ha) (div_pow_mem_span_of_mem_span_mul hjR hj0 hc hb)
  | zero => rw [zero_div]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [add_div]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    have : (r • x) / j ^ (n + (c + t)) = (r : K) * (x / j ^ (n + (c + t))) := by rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]
    rw [this]; exact mul_mem_span (le_adjoin _ _ r.2) hx
end

theorem sub_mul_div_generator_pow_mem_span {𝒬 : List X.L.FormField} (hX : X.Hypotheses 𝒬) {P : LocalData X} {xs : List (X.L.FormField × ℕ)} (hP : P.IsAdapted xs) {c t : ℕ} (hc : c + t ≤ 2 * P.e) {x h H w : X.L.FormField}
    (hx : x ≠ 0) (hk : ArtinReesAt X P.s P.d c (monomialMultipleIdeal X.L X.ξ x) x P.R) (hh : h ∈ monomialMultipleIdeal X.L X.ξ x P.R) (hu : IsUnitIn X.ξ (h / x))
    (hH : H ∈ monomialMultipleIdeal X.L X.ξ x P.R) (hw : w ∈ P.unitFractionAlgebra) (hm : H / h - w ∈ nonunitsIn X.ξ) :
    (H - w * h) / P.j ^ t ∈ Submodule.span P.centerDilatedAlgebra {f | ∃ p ∈ P.idealQuotient, ∃ H' ∈ monomialMultipleIdeal X.L X.ξ x P.R, f = p * H'} := by
  have hξ := hX.isLocalSubalgebra_centerAlgebra
  have hj0 : P.j ≠ 0 := hP.ju.2.1
  have hh0 : h ≠ 0 := fun h0 => hu.2.1 (by rw [h0, zero_div])
  obtain ⟨α', hα', σ', hσ', hσu, rfl⟩ := (mem_centerOn_iff hP.isLocalSubalgebra_blowupPoint hP.blowupChart_le_blowupPoint).1 hw
  obtain ⟨N1, F1, hF1, e1⟩ := exists_eq_div_pow_of_mem_adjoinSet hP.jmem hj0 hα'
  obtain ⟨N2, F2, hF2, e2⟩ := exists_eq_div_pow_of_mem_adjoinSet hP.jmem hj0 hσ'
  have hjp : ∀ n : ℕ, P.j ^ n ∈ ((Submodule.span P.R P.baseIdealAt) ^ n : Submodule P.R X.L.FormField) := fun n => Submodule.pow_mem_pow _ (subset_span hP.jmem) n
  have hα : F1 * P.j ^ (N2 + c) ∈ ((Submodule.span P.R P.baseIdealAt) ^ (N1 + N2 + c) : Submodule P.R X.L.FormField) := by
    rw [add_assoc, pow_add]; exact Submodule.mul_mem_mul hF1 (hjp _)
  have hσ : F2 * P.j ^ (N1 + c) ∈ ((Submodule.span P.R P.baseIdealAt) ^ (N1 + N2 + c) : Submodule P.R X.L.FormField) := by
    have : N1 + N2 + c = N2 + (N1 + c) := by omega
    rw [this, pow_add]; exact Submodule.mul_mem_mul hF2 (hjp _)
  have hy1 : F2 * P.j ^ (N1 + c) * H - F1 * P.j ^ (N2 + c) * h ∈ idealMul (idealPow (X.baseIdeal P.s P.d) (N1 + N2 + c)) (monomialMultipleIdeal X.L X.ξ x) P.R :=
    Submodule.sub_mem _ (subset_span ⟨_, hσ, H, hH, rfl⟩) (subset_span ⟨_, hα, h, hh, rfl⟩)
  have eq1 : F2 * P.j ^ (N1 + c) * H - F1 * P.j ^ (N2 + c) * h = P.j ^ (N1 + N2 + c) * σ' * h * (H / h - α' / σ') := by
    have hs0 := hσu.2.1
    have f1 : F1 = α' * P.j ^ N1 := by rw [e1]; field_simp
    have f2 : F2 = σ' * P.j ^ N2 := by rw [e2]; field_simp
    have e5 : P.j ^ (N1 + N2 + c) * σ' * h * (H / h - α' / σ') = P.j ^ (N1 + N2 + c) * (σ' * H - α' * h) := by
      field_simp
    rw [e5, f1, f2, pow_add, pow_add, pow_add, pow_add]
    ring
  have hy2 : (F2 * P.j ^ (N1 + c) * H - F1 * P.j ^ (N2 + c) * h) / x ∈ nonunitsIn X.ξ := by
    have e3 : (F2 * P.j ^ (N1 + c) * H - F1 * P.j ^ (N2 + c) * h) / x = (P.j ^ (N1 + N2 + c) * σ' * (h / x)) * (H / h - α' / σ') := by
      rw [eq1]; field_simp
    rw [e3]
    exact mul_mem_nonunitsIn hξ (mul_mem (mul_mem (pow_mem hP.ju.1 _) (hP.le hσu.1)) hu.1) hm
  have hy3 := div_pow_add_mem_span_of_mem_pow_mul_span (J0 := P.baseIdealAt) hP.generator_mem_point hj0 hc (hk (N1 + N2) _ hy1 hy2)
  have e4 : (H - α' / σ' * h) / P.j ^ t = σ'⁻¹ * ((F2 * P.j ^ (N1 + c) * H - F1 * P.j ^ (N2 + c) * h) / P.j ^ (N1 + N2 + (c + t))) := by
    have := hσu.2.1
    rw [eq1, ← add_assoc, pow_add _ _ t]
    field_simp
  rw [e4]
  exact mul_mem_span (centerOn_mono _ (le_adjoin _ _) (subset_adjoin _ _ ⟨σ', hσ', hσu, rfl⟩)) (mem_span_of_le ((le_adjoin _ _).trans (le_centerOn _ _)) hy3)

end Desingularization.SemistableReduction.LevelIdeals.Dilatation
