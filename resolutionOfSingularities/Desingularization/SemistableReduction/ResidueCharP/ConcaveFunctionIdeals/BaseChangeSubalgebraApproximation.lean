import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.GroundReduction
open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals
universe u

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem inclusion_mem_baseChangeSubalgebra_of_mem (L : FunctionFieldForm g K) (S : Subalgebra L.valuation.integer L.FormField) {s : L.FormField} (hs : s ∈ S) :
    L.incl s ∈ L.baseChangeSubalgebra S :=
  Algebra.subset_adjoin ⟨s, hs, rfl⟩

theorem algebraMap_mem_baseChangeSubalgebra (L : FunctionFieldForm g K) (S : Subalgebra L.valuation.integer L.FormField) {c : g.Eb} (hc : g.vE c ≤ 1) :
    algebraMap g.Eb K c ∈ L.baseChangeSubalgebra S :=
  (L.baseChangeSubalgebra S).algebraMap_mem (⟨c, hc⟩ : g.vE.integer)

theorem mem_baseChangePoint_of_mem_baseChangeSubalgebra (L : FunctionFieldForm g K) (S : Subalgebra L.valuation.integer L.FormField) {x : K} (hx : x ∈ L.baseChangeSubalgebra S) :
    x ∈ L.baseChangePoint S :=
  Algebra.subset_adjoin (Or.inl hx)

theorem exists_sum_of_mem_baseChangeSubalgebra (L : FunctionFieldForm g K) (S : Subalgebra L.valuation.integer L.FormField) {x : K} (hx : x ∈ L.baseChangeSubalgebra S) :
    ∃ (n : ℕ) (c : Fin n → g.Eb) (s : Fin n → L.FormField), (∀ i, g.vE (c i) ≤ 1) ∧ (∀ i, s i ∈ S) ∧
      x = ∑ i, algebraMap g.Eb K (c i) * L.incl (s i) := by
  have hspan : x ∈ Submodule.span g.vE.integer (L.incl '' (S : Set L.FormField)) := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact Submodule.subset_span hx
    | algebraMap r =>
      have : algebraMap g.vE.integer K r = r • L.incl 1 := by rw [map_one, Algebra.smul_def, mul_one]
      rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, S.one_mem, rfl⟩)
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | mul x y _ _ hx hy =>
      have := Submodule.mul_mem_mul hx hy
      rw [Submodule.span_mul_span] at this
      refine Submodule.span_mono ?_ this
      rintro _ ⟨a, ⟨s, hs, rfl⟩, b, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨s * t, S.mul_mem hs ht, map_mul _ _ _⟩
  obtain ⟨n, f, h, rfl⟩ := Submodule.mem_span_set'.1 hspan
  refine ⟨n, fun i => (f i : g.Eb), fun i => (h i).2.choose, fun i => (f i).2,
    fun i => (h i).2.choose_spec.1, ?_⟩
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, (h i).2.choose_spec.2]; rfl

theorem exists_add_sum_small_of_mem_baseChangeSubalgebra (L : FunctionFieldForm g K) (S : Subalgebra L.valuation.integer L.FormField) {x : K} (hx : x ∈ L.baseChangeSubalgebra S) :
    ∃ s ∈ S, ∃ (n : ℕ) (c : Fin n → g.Eb) (t : Fin n → L.FormField), (∀ i, g.vE (c i) < 1) ∧ (∀ i, t i ∈ S) ∧
      x = L.incl s + ∑ i, algebraMap g.Eb K (c i) * L.incl (t i) := by
  obtain ⟨n, c, t, hc, ht, rfl⟩ := exists_sum_of_mem_baseChangeSubalgebra L S hx
  choose r hr hrl using fun i => g.full (c i) (hc i)
  have hr1 : ∀ i, g.vE (r i) ≤ 1 := fun i => (valuation_le_one_and_eq_one_of_sub_lt_one (hrl i)).1 (hc i)
  refine ⟨∑ i, algebraMap L.E L.FormField ⟨r i, L.le (hr i)⟩ * t i,
    Subalgebra.sum_mem _ fun i _ => S.mul_mem (S.algebraMap_mem (⟨⟨r i, L.le (hr i)⟩, hr1 i⟩ : L.valuation.integer)) (ht i),
    n, fun i => c i - r i, t, hrl, ht, ?_⟩
  simp only [map_sum, map_mul, L.compat, map_sub, sub_mul, Finset.sum_sub_distrib]
  abel

def smallConstants (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] : Set K := {x | ∃ c : g.Eb, g.vE c < 1 ∧ x = algebraMap g.Eb K c}

theorem exists_sub_mem_span_smallConstants_of_mem_baseChangePoint (L : FunctionFieldForm g K) (S : Subalgebra L.valuation.integer L.FormField) {x : K} (hx : x ∈ L.baseChangePoint S) :
    ∃ x₀ ∈ S, x - L.incl x₀ ∈ Submodule.span (L.baseChangePoint S) (smallConstants g K) := by
  have hSR : ∀ s ∈ S, L.incl s ∈ L.baseChangePoint S := fun s hs => mem_baseChangePoint_of_mem_baseChangeSubalgebra L S (inclusion_mem_baseChangeSubalgebra_of_mem L S hs)
  have hsm : ∀ c : g.Eb, g.vE c < 1 → algebraMap g.Eb K c ∈ Submodule.span (L.baseChangePoint S) (smallConstants g K) :=
    fun c hc => Submodule.subset_span ⟨c, hc, rfl⟩
  have hmulR : ∀ a ∈ L.baseChangePoint S, ∀ w ∈ Submodule.span (L.baseChangePoint S) (smallConstants g K), a * w ∈ Submodule.span (L.baseChangePoint S) (smallConstants g K) :=
    fun a ha w hw => by
      have := Submodule.smul_mem _ (⟨a, ha⟩ : L.baseChangePoint S) hw
      rwa [Subalgebra.smul_def, smul_eq_mul] at this
  have hupA : ∀ b ∈ L.baseChangeSubalgebra S, ∃ x₀ ∈ S, b - L.incl x₀ ∈ Submodule.span (L.baseChangePoint S) (smallConstants g K) := by
    intro b hb
    obtain ⟨s₀, hs₀, n, c, t, hc, ht, hbe⟩ := exists_add_sum_small_of_mem_baseChangeSubalgebra L S hb
    refine ⟨s₀, hs₀, ?_⟩
    rw [hbe, add_sub_cancel_left]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [mul_comm]; exact hmulR _ (hSR _ (ht i)) _ (hsm _ (hc i))
  have hx' := hx
  unfold FunctionFieldFormOver.baseChangePoint Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt at hx'
  induction hx' using Algebra.adjoin_induction with
  | mem x hx1 =>
    rcases hx1 with hx1 | ⟨b, hb, rfl⟩
    · exact hupA x hx1
    · obtain ⟨s₀, hs₀, n, c, t, hc, ht, hbe⟩ := exists_add_sum_small_of_mem_baseChangeSubalgebra L S b.2
      have hw : (∑ i, algebraMap g.Eb K (c i) * L.incl (t i)) ∈ Submodule.span (L.baseChangePoint S) (smallConstants g K) :=
        Submodule.sum_mem _ fun i _ => by rw [mul_comm]; exact hmulR _ (hSR _ (ht i)) _ (hsm _ (hc i))
      have hsU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S s₀ := by
        by_contra hns
        apply hb
        have h1 : (⟨L.incl s₀, inclusion_mem_baseChangeSubalgebra_of_mem L S hs₀⟩ : L.baseChangeSubalgebra S) ∈ L.extendedMaxIdeal S :=
          Ideal.subset_span (Or.inl ⟨s₀, ⟨hs₀, hns⟩, rfl⟩)
        have h2 : b - ⟨L.incl s₀, inclusion_mem_baseChangeSubalgebra_of_mem L S hs₀⟩ ∈ L.extendedMaxIdeal S := by
          have : b - ⟨L.incl s₀, inclusion_mem_baseChangeSubalgebra_of_mem L S hs₀⟩ = ∑ i, (⟨algebraMap g.Eb K (c i), algebraMap_mem_baseChangeSubalgebra L S (hc i).le⟩ :
              L.baseChangeSubalgebra S) * ⟨L.incl (t i), inclusion_mem_baseChangeSubalgebra_of_mem L S (ht i)⟩ := by
            apply Subtype.ext
            push_cast
            rw [hbe, add_sub_cancel_left]
          rw [this]
          exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span (Or.inr ⟨c i, hc i, rfl⟩))
        have := Ideal.add_mem _ h2 h1
        rwa [sub_add_cancel] at this
      have hbinv : (b : K)⁻¹ ∈ L.baseChangePoint S := Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
      refine ⟨s₀⁻¹, hsU.2.2, ?_⟩
      have : (b : K)⁻¹ - L.incl s₀⁻¹ = (-((b : K)⁻¹ * L.incl s₀⁻¹)) * (∑ i, algebraMap g.Eb K (c i) * L.incl (t i)) := by
        have hb0 : (b : K) ≠ 0 := by
          intro h0
          apply hb
          have : b = 0 := Subtype.ext h0
          rw [this]; exact (L.extendedMaxIdeal S).zero_mem
        have hs0' : L.incl s₀ ≠ 0 := (map_ne_zero L.incl).2 hsU.2.1
        have h3 : (∑ i, algebraMap g.Eb K (c i) * L.incl (t i)) = (b : K) - L.incl s₀ := by rw [hbe]; ring
        rw [h3, map_inv₀]; field_simp; ring
      rw [this]
      exact hmulR _ ((L.baseChangePoint S).neg_mem ((L.baseChangePoint S).mul_mem hbinv (hSR _ hsU.2.2))) _ hw
  | algebraMap r =>
    exact hupA _ ((L.baseChangeSubalgebra S).algebraMap_mem r)
  | add x y hx1 hy1 ihx ihy =>
    have hxR : x ∈ L.baseChangePoint S := hx1
    have hyR : y ∈ L.baseChangePoint S := hy1
    obtain ⟨x₀, hx₀, hxw⟩ := ihx hxR
    obtain ⟨y₀, hy₀, hyw⟩ := ihy hyR
    refine ⟨x₀ + y₀, S.add_mem hx₀ hy₀, ?_⟩
    have : x + y - L.incl (x₀ + y₀) = (x - L.incl x₀) + (y - L.incl y₀) := by rw [map_add]; ring
    rw [this]; exact Submodule.add_mem _ hxw hyw
  | mul x y hx1 hy1 ihx ihy =>
    have hxR : x ∈ L.baseChangePoint S := hx1
    have hyR : y ∈ L.baseChangePoint S := hy1
    obtain ⟨x₀, hx₀, hxw⟩ := ihx hxR
    obtain ⟨y₀, hy₀, hyw⟩ := ihy hyR
    refine ⟨x₀ * y₀, S.mul_mem hx₀ hy₀, ?_⟩
    have : x * y - L.incl (x₀ * y₀) = x * (y - L.incl y₀) + L.incl y₀ * (x - L.incl x₀) := by rw [map_mul]; ring
    rw [this]
    exact Submodule.add_mem _ (hmulR _ hxR _ hyw) (hmulR _ (hSR _ hy₀) _ hxw)

theorem exists_restrict_sub_mem_span_smallConstants (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (hP : IsPointDefinedOverForm L R) {x : K} (hx : x ∈ R) :
    ∃ x₀ ∈ L.restrictSubalgebra R, x - L.incl x₀ ∈ Submodule.span R (smallConstants g K) := by
  have h1 : x ∈ L.baseChangePoint (L.restrictSubalgebra R) := hP ▸ hx
  obtain ⟨x₀, hx₀, hw⟩ := exists_sub_mem_span_smallConstants_of_mem_baseChangePoint L (L.restrictSubalgebra R) h1
  refine ⟨x₀, hx₀, ?_⟩
  have hP' : L.baseChangePoint (L.restrictSubalgebra R) = R := hP.symm
  rw [hP'] at hw
  exact hw

theorem mem_nonunitsIn_of_mem_span_smallConstants (R : Subalgebra g.vE.integer K) (hV : IsVertical g R) (hI : ∃ M : Submodule R K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R)
    {w : K} (hw : w ∈ Submodule.span R (smallConstants g K)) : w ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := by
  obtain ⟨M, hM⟩ := hI
  rw [← hM]
  refine (Submodule.span_le (p := M)).2 ?_ hw
  rintro _ ⟨c, hc, rfl⟩
  rw [hM]; exact algebraMap_mem_nonunitsIn_of_isVertical_of_lt_one R hV hc

theorem exists_restrict_nonunit_sub_mem_span_smallConstants (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (hV : IsVertical g R) (hP : IsPointDefinedOverForm L R)
    (hI : ∃ M : Submodule R K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) {x : K} (hx : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) :
    ∃ x₀ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (L.restrictSubalgebra R), x - L.incl x₀ ∈ Submodule.span R (smallConstants g K) := by
  obtain ⟨x₀, hx₀, hw⟩ := exists_restrict_sub_mem_span_smallConstants L R hP hx.1
  refine ⟨x₀, mem_nonunitsIn_restrictSubalgebra_of_inclusion_mem_nonunitsIn L R ?_, hw⟩
  have hwN := mem_nonunitsIn_of_mem_span_smallConstants R hV hI hw
  obtain ⟨M, hM⟩ := hI
  rw [← hM] at hx hwN ⊢
  have := M.sub_mem hx hwN
  rwa [sub_sub_cancel] at this

theorem isUnitIn_of_sub_mem_nonunitsIn (R : Subalgebra g.vE.integer K) (hI : ∃ M : Submodule R K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) {a b : K}
    (ha : a ∈ R) (hb : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R b) (hab : a - b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R a := by
  obtain ⟨M, hM⟩ := hI
  by_contra hna
  have h1 : a ∈ M := by
    have : a ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := ⟨ha, hna⟩
    rw [← hM] at this; exact this
  have h2 : a - b ∈ M := by rw [← hM] at hab; exact hab
  have h3 : b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := by
    rw [← hM]
    have := M.sub_mem h1 h2
    rwa [sub_sub_cancel] at this
  exact h3.2 hb

theorem mem_nonunitsIn_of_sub_mem_nonunitsIn (R : Subalgebra g.vE.integer K) (hI : ∃ M : Submodule R K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) {a b : K}
    (hb : b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) (hab : a - b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) : a ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := by
  obtain ⟨M, hM⟩ := hI
  rw [← hM] at hb hab ⊢
  have := M.add_mem hab hb
  rwa [sub_add_cancel] at this

theorem prod_sub_prod_mem_of_sub_mem (R : Subalgebra g.vE.integer K) (M : Submodule R K) {ι : Type*} (s : Finset ι) (a b : ι → K)
    (ha : ∀ i, a i ∈ R) (hb : ∀ i, b i ∈ R) (hab : ∀ i, a i - b i ∈ M) : ∏ i ∈ s, a i - ∏ i ∈ s, b i ∈ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have : a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i =
        (⟨a j, ha j⟩ : R) • (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (⟨∏ i ∈ s, b i, R.prod_mem fun i _ => hb i⟩ : R) • (a j - b j) := by
      simp only [Subalgebra.smul_def, smul_eq_mul]; ring
    rw [this]
    exact M.add_mem (M.smul_mem _ ih) (M.smul_mem _ (hab j))

theorem pow_sub_pow_mem_of_sub_mem (R : Subalgebra g.vE.integer K) (M : Submodule R K) {a b : K} (ha : a ∈ R) (hb : b ∈ R) (hab : a - b ∈ M)
    (n : ℕ) : a ^ n - b ^ n ∈ M := by
  have := prod_sub_prod_mem_of_sub_mem R M (Finset.range n) (fun _ => a) (fun _ => b) (fun _ => ha) (fun _ => hb) (fun _ => hab)
  simpa using this

theorem aeval_sub_aeval_mem_of_sub_mem (R : Subalgebra g.vE.integer K) (M : Submodule R K) {σ : Type} (x x' : σ → K) (hx : ∀ i, x i ∈ R)
    (hx' : ∀ i, x' i ∈ R) (hd : ∀ i, x i - x' i ∈ M) (q : MvPolynomial σ g.Eb) (hq : ∀ m, g.vE (q.coeff m) ≤ 1) :
    MvPolynomial.aeval x q - MvPolynomial.aeval x' q ∈ M := by
  classical
  have h0 : MvPolynomial.aeval x q - MvPolynomial.aeval x' q = ∑ m ∈ q.support,
      algebraMap g.Eb K (q.coeff m) * ((m.prod fun i k => x i ^ k) - (m.prod fun i k => x' i ^ k)) := by
    conv_lhs => rw [q.as_sum]
    rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, ← mul_sub]
  rw [h0]
  refine M.sum_mem fun m _ => ?_
  have h1 : (m.prod fun i k => x i ^ k) - (m.prod fun i k => x' i ^ k) ∈ M :=
    prod_sub_prod_mem_of_sub_mem R M m.support (fun i => x i ^ m i) (fun i => x' i ^ m i) (fun i => R.pow_mem (hx i) _)
      (fun i => R.pow_mem (hx' i) _) (fun i => pow_sub_pow_mem_of_sub_mem R M (hx i) (hx' i) (hd i) _)
  have := M.smul_mem (⟨algebraMap g.Eb K (q.coeff m), algebraMap_valuedField_mem_subalgebra R (hq m)⟩ : R) h1
  rwa [Subalgebra.smul_def, smul_eq_mul] at this

theorem aeval_optionElim_sub_inclusion_mem (L : FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (M : Submodule R K) {d : ℕ} (W₁ : Fin d → L.FormField)
    (hW : ∀ i, W₁ i ∈ L.restrictSubalgebra R) {f : K} {f₀ : L.FormField} (hf : f ∈ R) (hf₀ : f₀ ∈ L.restrictSubalgebra R) (hd : f - L.incl f₀ ∈ M)
    (q : MvPolynomial (Option (Fin d)) L.E) (hq : ∀ m, L.valuation (q.coeff m) ≤ 1) :
    MvPolynomial.aeval (fun o => Option.elim o f (fun i => L.incl (W₁ i))) (L.toDiscreteSubfieldOver.mapToGround q) -
      L.incl (MvPolynomial.aeval (fun o => Option.elim o f₀ W₁) q) ∈ M := by
  rw [inclusion_aeval]
  refine aeval_sub_aeval_mem_of_sub_mem R M _ _ ?_ ?_ ?_ _ (fun m => by rw [DiscreteSubfieldOver.coeff_mapToGround]; exact hq m)
  · rintro (_ | i)
    · exact hf
    · exact hW i
  · rintro (_ | i)
    · exact hf₀
    · exact hW i
  · rintro (_ | i)
    · exact hd
    · simp
end

end Desingularization.SemistableReduction.LevelIdeals
