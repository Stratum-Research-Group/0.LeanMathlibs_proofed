import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.AdjoinedChartEtale
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.Domination
open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals
universe u

theorem isAlgebraic_discreteSubfield {kk : Type u} [Field kk] {g : RankOneBase kk} (L : DiscreteSubfield g) (x : g.Eb) : IsAlgebraic L.E x := by
  obtain ⟨q, hq, hx⟩ := g.isAlgebraic_discreteSubfield x
  refine ⟨q.map (Subfield.inclusion L.le), (Polynomial.map_ne_zero_iff (Subfield.inclusion L.le).injective).2 hq, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  exact hx

theorem dominatingPointMemAdjoinedChart {kk : Type u} [Field kk] (g : RankOneBase kk) : DominatingPointMemAdjoinedChart g := by
  intro A L 𝔰 hOK hM S hS A' r s m t e z hC hSA hN R hR hd
  obtain ⟨R0, hR0, j, hj, hj0, N, hNe, ⟨P, hP, hRP⟩, hdR0⟩ := hR
  obtain ⟨S0, hS0, j', hj', hj0', N', hNe', hSN', hdS0⟩ := hS
  obtain ⟨q, hq, hSq⟩ := hSA
  set A'' := adjoinTermsChart L A' t e with hA''
  have hlR : IsLocalRing R := by rw [hRP]; exact RestrictedLocalization.isLocalRing_localizationAt hP
  have hnR : ∀ x : A.K, IsIntegral R x → x ∈ R := by
    intro x hx
    rw [hRP] at hx ⊢
    refine mem_localizationAt_of_isIntegral N (fun y hy => ?_) P hP x hx
    rw [hNe] at hy ⊢
    exact mem_normalization_of_isIntegral _ y hy
  have hA'S : A' ≤ S := by rw [hSq]; exact fun x hx => RestrictedLocalization.mem_localizationAt_of_mem _ hx
  have hSR : ∀ x ∈ S, L.incl x ∈ R := fun x hx => hd.1 hx
  obtain ⟨hPA, -⟩ := hC.2.2.1
  have hAR : A'' ≤ R := by
    refine Algebra.adjoin_le ?_
    rintro x (⟨w, hw, rfl⟩ | ⟨b, hb, rfl⟩)
    · exact hSR w (hA'S hw)
    · obtain ⟨n, hn, hpw⟩ := exists_pow_monomialTerm_mem_of_polytopeMonoid L (isAlgebraic_discreteSubfield L.toDiscreteSubfieldOver) t e R
        (fun b' hb' => hSR _ (hA'S (hPA (Algebra.subset_adjoin (Or.inl (Or.inl ⟨b', hb', rfl⟩)))))) b hb
      refine hnR _ ⟨Polynomial.X ^ n - Polynomial.C (⟨_, hpw⟩ : R), Polynomial.monic_X_pow_sub_C _ hn.ne', ?_⟩
      simp [Polynomial.eval₂_sub]
  obtain ⟨T, ⟨p, hp, hTp⟩, hdT⟩ := exists_mem_spec_dominates_of_le hAR
  have hA''T : A'' ≤ T := by rw [hTp]; exact fun x hx => RestrictedLocalization.mem_localizationAt_of_mem _ hx
  have hnT : ∀ x : A.K, IsIntegral T x → x ∈ T := by
    intro x hx
    rw [hTp] at hx ⊢
    exact mem_localizationAt_of_isIntegral A'' hN p hp x hx
  have hST : ∀ x ∈ S, L.incl x ∈ T := by
    intro x hx
    have hx' := hx
    rw [hSq] at hx'
    obtain ⟨a, b, hb, hab⟩ := RestrictedLocalization.exists_mul_eq_of_mem_localizationAt hq hx'
    have hbS : (b : L.FormField)⁻¹ ∈ S := by rw [hSq]; exact RestrictedLocalization.inv_mem_localizationAt hb
    have hb0 : (b : L.FormField) ≠ 0 := by
      intro h0
      exact hb (by rw [show b = 0 from Subtype.ext h0]; exact Ideal.zero_mem _)
    have hbT : L.incl b ∈ T := hA''T (Algebra.subset_adjoin (Or.inl ⟨b, b.2, rfl⟩))
    have haT : L.incl a ∈ T := hA''T (Algebra.subset_adjoin (Or.inl ⟨a, a.2, rfl⟩))
    have hbU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn T (L.incl b) := isUnitIn_of_dominates hdT hbT
      ⟨hSR _ (hA'S b.2), (map_ne_zero L.incl).2 hb0, by rw [← map_inv₀]; exact hSR _ hbS⟩
    have : L.incl x = L.incl a * (L.incl b)⁻¹ := by
      rw [← hab, map_mul, mul_assoc, mul_inv_cancel₀ hbU.2.1, mul_one]
    rw [this]
    exact T.mul_mem haT hbU.2.2
  have hS0eq : L.restrictSubalgebra R0 = S0 := by
    haveI := isLocalRing_restrictSubalgebra L R
    obtain ⟨O, hO, hdO⟩ := exists_valuationRing_dominates (L.restrictSubalgebra R)
    exact hOK.var.2 _ ⟨R0, hR0, rfl⟩ _ hS0 O hO (dominates_trans_of_dominates hdO (restrictSubalgebra_dominates_of_dominates L hdR0)) (dominates_trans_of_dominates hdO (dominates_trans_of_dominates hd hdS0))
  have hR0T : R0 ≤ T := by
    obtain ⟨cs, -, hcs, hX⟩ := hOK.cov
    have hR0' : R0 ∈ ⋃ AX ∈ cs, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec AX := hX ▸ hR0
    simp only [Set.mem_iUnion] at hR0'
    obtain ⟨AX, hAX, p0, hp0, hR0p⟩ := hR0'
    have hAXR0 : AX ≤ R0 := by rw [hR0p]; exact fun x hx => RestrictedLocalization.mem_localizationAt_of_mem _ hx
    have hAXT : AX ≤ T := by
      rw [(hcs AX hAX).2]
      refine Algebra.adjoin_le ?_
      rintro x ⟨w, hw, rfl⟩
      refine hST w (hdS0.1 ?_)
      rw [← hS0eq]
      exact hAXR0 hw
    rw [hR0p]
    exact localizationAt_le_of_dominates hAXT (hR0p ▸ hdR0.1) hdT
  have hfS : ∀ f ∈ 𝔰 S0, f / j' ∈ S := by
    intro f hf
    obtain ⟨pN, -, hSpN⟩ := hSN'
    rw [hSpN]
    refine RestrictedLocalization.mem_localizationAt_of_mem _ ?_
    rw [hNe']
    have h1 : f / j' ∈ Algebra.adjoin L.valuation.integer ((S0 : Set L.FormField) ∪ (fun f => f / j') '' 𝔰 S0) :=
      Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)
    exact Algebra.subset_adjoin (isIntegral_algebraMap (R := Algebra.adjoin L.valuation.integer ((S0 : Set L.FormField) ∪ (fun f => f / j') '' 𝔰 S0))
      (A := L.FormField) (x := ⟨_, h1⟩))
  have hij0 : L.incl j' ≠ 0 := (map_ne_zero L.incl).2 hj0'
  have hsT : ∀ y ∈ extendedIdeal L 𝔰 R0, y / L.incl j' ∈ T := by
    intro y hy
    have hy' : y ∈ Submodule.span R0 (L.incl '' 𝔰 S0) := by rw [← hS0eq]; exact hy
    clear hy
    induction hy' using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨f, hf, rfl⟩ := hy
      rw [← map_div₀]; exact hST _ (hfS f hf)
    | zero => rw [zero_div]; exact T.zero_mem
    | add y w _ _ h1 h2 => rw [add_div]; exact T.add_mem h1 h2
    | smul a y _ h1 =>
      have : (a • y) / L.incl j' = (a : A.K) * (y / L.incl j') := by rw [Algebra.smul_def, mul_div_assoc]; rfl
      rw [this]; exact T.mul_mem (hR0T a.2) h1
  have hD : Algebra.adjoin g.vE.integer ((R0 : Set A.K) ∪ (fun f => f / j) '' extendedIdeal L 𝔰 R0) ≤ N := by
    rw [hNe]; exact self_le_normalization _
  have hNR : N ≤ R := by rw [hRP]; exact fun x hx => RestrictedLocalization.mem_localizationAt_of_mem _ hx
  have hj'up : L.incl j' ∈ extendedIdeal L 𝔰 R0 := by
    show L.incl j' ∈ Submodule.span R0 (L.incl '' 𝔰 (L.restrictSubalgebra R0))
    rw [hS0eq]; exact Submodule.subset_span ⟨j', hj', rfl⟩
  have hτU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn T (j / L.incl j') := by
    refine isUnitIn_of_dominates hdT (hsT j hj) ⟨hdT.1 (hsT j hj), div_ne_zero hj0 hij0, ?_⟩
    rw [inv_div]
    exact hNR (hD (Algebra.subset_adjoin (Or.inr ⟨_, hj'up, rfl⟩)))
  have hDT : Algebra.adjoin g.vE.integer ((R0 : Set A.K) ∪ (fun f => f / j) '' extendedIdeal L 𝔰 R0) ≤ T := by
    refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨y, hy, rfl⟩)
    · exact hR0T hx
    · have : y / j = y / L.incl j' * (j / L.incl j')⁻¹ := by
        rw [inv_div, div_mul_div_comm, mul_comm y, mul_div_mul_left _ _ hij0]
      show y / j ∈ T
      rw [this]
      exact T.mul_mem (hsT y hy) hτU.2.2
  have hNLeT : N ≤ T := by
    intro x hx
    rw [hNe] at hx
    exact hnT x (isIntegral_of_le hDT (mem_normalization_iff.1 hx))
  have hLe : R ≤ T := by
    rw [hRP]
    exact localizationAt_le_of_dominates hNLeT (hRP ▸ le_rfl) hdT
  exact ⟨p, hp, (le_antisymm hLe hdT.1).trans hTp⟩

end Desingularization.SemistableReduction.LevelIdeals
