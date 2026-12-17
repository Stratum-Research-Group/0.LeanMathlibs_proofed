import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.VerticalBaseChange
open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

def smallConstants (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] : Set K := {x | ∃ c : g.Eb, g.vE c < 1 ∧ x = algebraMap g.Eb K c}

theorem exists_sub_mem_span_smallConstants_of_mem_baseChange (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (S : Subalgebra kk L.formField) {x : K} (hx : x ∈ L.baseChangeLocalization S) :
    ∃ x₀ ∈ S, x - L.incl x₀ ∈ Submodule.span (L.baseChangeLocalization S) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.smallConstants g K) := by
  have hSR : ∀ s ∈ S, L.incl s ∈ L.baseChangeLocalization S := fun s hs => L.mem_baseChangeLocalization_of_mem S (L.embedding_mem_baseChangeSubalgebra S hs)
  have hsm : ∀ c : g.Eb, g.vE c < 1 → algebraMap g.Eb K c ∈ Submodule.span (L.baseChangeLocalization S) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.smallConstants g K) :=
    fun c hc => Submodule.subset_span ⟨c, hc, rfl⟩
  have hmulR : ∀ a ∈ L.baseChangeLocalization S, ∀ w ∈ Submodule.span (L.baseChangeLocalization S) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.smallConstants g K), a * w ∈ Submodule.span (L.baseChangeLocalization S) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.smallConstants g K) :=
    fun a ha w hw => by
      have := Submodule.smul_mem _ (⟨a, ha⟩ : L.baseChangeLocalization S) hw
      rwa [Subalgebra.smul_def, smul_eq_mul] at this
  have hupA : ∀ b ∈ L.baseChangeSubalgebra S, ∃ x₀ ∈ S, b - L.incl x₀ ∈ Submodule.span (L.baseChangeLocalization S) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.smallConstants g K) := by
    intro b hb
    obtain ⟨s₀, hs₀, n, c, t, hc, ht, hbe⟩ := L.exists_eq_add_sum_of_mem_baseChangeSubalgebra S hb
    refine ⟨s₀, hs₀, ?_⟩
    rw [hbe, add_sub_cancel_left]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [mul_comm]; exact hmulR _ (hSR _ (ht i)) _ (hsm _ (hc i))
  have hx' := hx
  unfold Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm.baseChangeLocalization Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt at hx'
  induction hx' using Algebra.adjoin_induction with
  | mem x hx1 =>
    rcases hx1 with hx1 | ⟨b, hb, rfl⟩
    · exact hupA x hx1
    · obtain ⟨s₀, hs₀, n, c, t, hc, ht, hbe⟩ := L.exists_eq_add_sum_of_mem_baseChangeSubalgebra S b.2
      have hw : (∑ i, algebraMap g.Eb K (c i) * L.incl (t i)) ∈ Submodule.span (L.baseChangeLocalization S) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.smallConstants g K) :=
        Submodule.sum_mem _ fun i _ => by rw [mul_comm]; exact hmulR _ (hSR _ (ht i)) _ (hsm _ (hc i))
      have hsU : Desingularization.LogRegularModels.IsUnitIn S s₀ := by
        by_contra hns
        apply hb
        have h1 : (⟨L.incl s₀, L.embedding_mem_baseChangeSubalgebra S hs₀⟩ : L.baseChangeSubalgebra S) ∈ L.extendedMaximalIdeal S :=
          Ideal.subset_span (Or.inl ⟨s₀, ⟨hs₀, hns⟩, rfl⟩)
        have h2 : b - ⟨L.incl s₀, L.embedding_mem_baseChangeSubalgebra S hs₀⟩ ∈ L.extendedMaximalIdeal S := by
          have : b - ⟨L.incl s₀, L.embedding_mem_baseChangeSubalgebra S hs₀⟩ = ∑ i, (⟨algebraMap g.Eb K (c i), L.algebraMap_mem_baseChangeSubalgebra S (hc i).le⟩ :
              L.baseChangeSubalgebra S) * ⟨L.incl (t i), L.embedding_mem_baseChangeSubalgebra S (ht i)⟩ := by
            apply Subtype.ext
            push_cast
            rw [hbe, add_sub_cancel_left]
          rw [this]
          exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inr ⟨c i, hc i, rfl⟩))
        have := Ideal.add_mem _ h2 h1
        rwa [sub_add_cancel] at this
      have hbinv : (b : K)⁻¹ ∈ L.baseChangeLocalization S := Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
      have hb0 : (b : K) ≠ 0 := by
        intro h0
        apply hb
        have : b = 0 := Subtype.ext h0
        rw [this]; exact (L.extendedMaximalIdeal S).zero_mem
      refine ⟨s₀⁻¹, hsU.2.2, ?_⟩
      have hs0' : L.incl s₀ ≠ 0 := (map_ne_zero L.incl).2 hsU.2.1
      have : (b : K)⁻¹ - L.incl s₀⁻¹ = (-((b : K)⁻¹ * L.incl s₀⁻¹)) * (∑ i, algebraMap g.Eb K (c i) * L.incl (t i)) := by
        have h3 : (∑ i, algebraMap g.Eb K (c i) * L.incl (t i)) = (b : K) - L.incl s₀ := by rw [hbe]; ring
        rw [h3, map_inv₀]; field_simp; ring
      rw [this]
      exact hmulR _ ((L.baseChangeLocalization S).neg_mem ((L.baseChangeLocalization S).mul_mem hbinv (hSR _ hsU.2.2))) _ hw
  | algebraMap r =>
    exact hupA _ ((L.baseChangeSubalgebra S).algebraMap_mem r)
  | add x y hx1 hy1 ihx ihy =>
    have hxR : x ∈ L.baseChangeLocalization S := hx1
    have hyR : y ∈ L.baseChangeLocalization S := hy1
    obtain ⟨x₀, hx₀, hxw⟩ := ihx hxR
    obtain ⟨y₀, hy₀, hyw⟩ := ihy hyR
    refine ⟨x₀ + y₀, S.add_mem hx₀ hy₀, ?_⟩
    have : x + y - L.incl (x₀ + y₀) = (x - L.incl x₀) + (y - L.incl y₀) := by rw [map_add]; ring
    rw [this]; exact Submodule.add_mem _ hxw hyw
  | mul x y hx1 hy1 ihx ihy =>
    have hxR : x ∈ L.baseChangeLocalization S := hx1
    have hyR : y ∈ L.baseChangeLocalization S := hy1
    obtain ⟨x₀, hx₀, hxw⟩ := ihx hxR
    obtain ⟨y₀, hy₀, hyw⟩ := ihy hyR
    refine ⟨x₀ * y₀, S.mul_mem hx₀ hy₀, ?_⟩
    have : x * y - L.incl (x₀ * y₀) = x * (y - L.incl y₀) + L.incl y₀ * (x - L.incl x₀) := by rw [map_mul]; ring
    rw [this]
    exact Submodule.add_mem _ (hmulR _ hxR _ hyw) (hmulR _ (hSR _ hy₀) _ hxw)

theorem exists_comapSubalgebra_sub_mem_span_smallConstants (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (hP : Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver L R) {x : K} (hx : x ∈ R) :
    ∃ x₀ ∈ L.comapSubalgebra R, x - L.incl x₀ ∈ Submodule.span R (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.smallConstants g K) := by
  have h1 : x ∈ L.baseChangeLocalization (L.comapSubalgebra R) := hP ▸ hx
  obtain ⟨x₀, hx₀, hw⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_sub_mem_span_smallConstants_of_mem_baseChange L (L.comapSubalgebra R) h1
  refine ⟨x₀, hx₀, ?_⟩
  have hP' : L.baseChangeLocalization (L.comapSubalgebra R) = R := hP.symm
  rw [hP'] at hw
  exact hw

theorem mem_nonunitsIn_of_mem_span_smallConstants (R : Subalgebra g.vE.integer K) (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) (hI : ∃ M : Submodule R K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R)
    {w : K} (hw : w ∈ Submodule.span R (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.smallConstants g K)) : w ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := by
  obtain ⟨M, hM⟩ := hI
  rw [← hM]
  refine (Submodule.span_le (p := M)).2 ?_ hw
  rintro _ ⟨c, hc, rfl⟩
  rw [hM]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_nonunitsIn_of_valuation_lt_one R hV hc

theorem exists_nonUnits_sub_mem_span_smallConstants (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) (hP : Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver L R)
    (hI : ∃ M : Submodule R K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) {x : K} (hx : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) :
    ∃ x₀ ∈ Desingularization.LogRegularModels.nonUnits (L.comapSubalgebra R), x - L.incl x₀ ∈ Submodule.span R (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.smallConstants g K) := by
  obtain ⟨x₀, hx₀, hw⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_comapSubalgebra_sub_mem_span_smallConstants L R hP hx.1
  refine ⟨x₀, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_nonUnits_of_embedding_mem_nonunitsIn L R ?_, hw⟩
  have hwN := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_nonunitsIn_of_mem_span_smallConstants R hV hI hw
  obtain ⟨M, hM⟩ := hI
  rw [← hM] at hx hwN ⊢
  have := M.sub_mem hx hwN
  rwa [sub_sub_cancel] at this
end

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
