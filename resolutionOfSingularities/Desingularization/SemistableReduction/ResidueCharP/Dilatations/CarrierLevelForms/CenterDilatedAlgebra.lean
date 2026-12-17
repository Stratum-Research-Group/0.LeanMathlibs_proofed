import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.CenterAlgebra
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Submodule

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.Dilatation

variable {kk : Type u} [Field kk] {g : RankOneBase kk} {X : DilatationContext g}

private theorem div_mul_eq_add_pow_mul_div {F : Type u} [Field F] (H h u Eν E v Eμ Dd : F) (M : ℕ) (hh : h ≠ 0) (hE : Eν ≠ 0) (h1 : H = u * Eν * h + (v * Eμ) ^ M * Dd)
    (h2 : Eμ ^ M = Eν * E) : H / (h * Eν) = u + v ^ M * E * (Dd / h) := by
  rw [h1, mul_pow, h2]; field_simp

theorem exists_smul_eq_of_fg_of_sub_mem_maximalIdeal_smul {A M : Type*} [CommRing A] [IsLocalRing A] [AddCommGroup M] [Module A M] {N' : Submodule A M} {m : M} (hfg : N'.FG)
    (h : ∀ y ∈ N', ∃ a : A, y - a • m ∈ Submodule.span A {w | ∃ b ∈ IsLocalRing.maximalIdeal A, ∃ z ∈ N', w = b • z}) : ∀ y ∈ N', ∃ a : A, a • m = y := by
  have hNN : N' ≤ Submodule.span A {m} ⊔ IsLocalRing.maximalIdeal A • N' := by
    intro y hy
    obtain ⟨a, ha⟩ := h y hy
    have e : y = a • m + (y - a • m) := by abel
    rw [e]
    refine Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.smul_mem _ _ (subset_span rfl))) (Submodule.mem_sup_right ?_)
    refine (Submodule.span_le.2 ?_) ha
    rintro _ ⟨b, hb, z, hz, rfl⟩
    exact Submodule.smul_mem_smul hb hz
  have hle := Submodule.le_of_le_smul_of_le_jacobson_bot hfg (by rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]) hNN
  intro y hy
  exact Submodule.mem_span_singleton.1 (hle hy)

theorem LocalData.IsAdapted.centerDilatedAlgebra_le_centerAlgebra {P : LocalData X} {xs : List (X.L.FormField × ℕ)} (hP : P.IsAdapted xs) : P.centerDilatedAlgebra ≤ X.ξ := (centerOn_le hP.chartAlgebra_le_blowupPoint).trans hP.le
theorem LocalData.IsAdapted.isLocalSubalgebra_centerDilatedAlgebra {P : LocalData X} {xs : List (X.L.FormField × ℕ)} (hP : P.IsAdapted xs) : IsLocalSubalgebra P.centerDilatedAlgebra := isLocalSubalgebra_centerOn hP.isLocalSubalgebra_blowupPoint hP.chartAlgebra_le_blowupPoint
theorem LocalData.unitFractionAlgebra_le_centerDilatedAlgebra (P : LocalData X) : P.unitFractionAlgebra ≤ P.centerDilatedAlgebra := centerOn_mono _ (le_adjoin _ _)

theorem LocalData.IsAdapted.idealQuotient_subset_nonunits {𝒬 : List X.L.FormField} (hX : X.Hypotheses 𝒬) {P : LocalData X} {xs : List (X.L.FormField × ℕ)} (hP : P.IsAdapted xs) : P.idealQuotient ⊆ nonunitsIn P.centerDilatedAlgebra := by
  rintro _ ⟨i, hi, rfl⟩
  exact mem_nonunitsIn_of_le hP.centerDilatedAlgebra_le_centerAlgebra (le_centerOn _ _ (subset_adjoin _ _ ⟨i, hi, rfl⟩)) (div_mem_nonunitsIn hX.isLocalSubalgebra_centerAlgebra (hP.generators_subset_nonunitsIn hi) (isUnitIn_pow hP.ju _))

theorem IsResidueGenerator.exists_mem_unitFractionAlgebra_div_sub_mem_nonunits {𝒬 : List X.L.FormField} (hX : X.Hypotheses 𝒬) {P : LocalData X} {Hf : Set X.L.FormField} {x h : X.L.FormField} (hg : IsResidueGenerator P Hf x h)
    (resA : ∀ f ∈ P.centerDilatedAlgebra, ∃ c ∈ P.unitFractionAlgebra, f - c ∈ nonunitsIn X.ξ) {H : X.L.FormField} (hH : H ∈ monomialMultipleIdeal X.L X.ξ x P.R) : ∃ w ∈ P.unitFractionAlgebra, H / h - w ∈ nonunitsIn X.ξ := by
  obtain ⟨z, hz, hl⟩ := hg.res H hH
  obtain ⟨b, hb, hbl⟩ := exists_lift_mem_centerDilatedAlgebra_of_mem_residueImage hX.res hz
  obtain ⟨w, hw, hbw⟩ := resA b hb
  refine ⟨w, hw, ?_⟩
  have := add_mem_nonunitsIn hX.isLocalSubalgebra_centerAlgebra (hl.sub_mem_nonunits hX.res hbl) hbw
  rwa [sub_add_sub_cancel] at this

theorem div_mem_centerDilatedAlgebra_of_isResidueGenerator {𝒬 : List X.L.FormField} (hX : X.Hypotheses 𝒬) {Hf : Set X.L.FormField} (hHf : X.FinitelyGenerates 𝒬 Hf) {P : LocalData X} {xs : List (X.L.FormField × ℕ)} (hP : P.IsAdapted xs) {c : ℕ}
    (hc : c ≤ 2 * P.e) (resA : ∀ f ∈ P.centerDilatedAlgebra, ∃ c ∈ P.unitFractionAlgebra, f - c ∈ nonunitsIn X.ξ) {x h : X.L.FormField} (hx𝒬 : x ∈ 𝒬) (hx : x ≠ 0)
    (hk : ArtinReesAt X P.s P.d c (monomialMultipleIdeal X.L X.ξ x) x P.R) (hg : IsResidueGenerator P Hf x h) : ∀ H ∈ monomialMultipleIdeal X.L X.ξ x P.R, H / h ∈ P.centerDilatedAlgebra := by
  haveI : IsLocalRing P.centerDilatedAlgebra := isLocalSubalgebra_iff_isLocalRing.1 hP.isLocalSubalgebra_centerDilatedAlgebra
  have hh0 : h ≠ 0 := fun h0 => hg.unit.2.1 (by rw [h0, zero_div])
  have hfg : (Submodule.span P.centerDilatedAlgebra (monomialMultipleIdeal X.L X.ξ x P.R)).FG := by
    have e1 : Submodule.span P.centerDilatedAlgebra (monomialMultipleIdeal X.L X.ξ x P.R) = Submodule.span P.centerDilatedAlgebra (Hf ∩ monomialMultipleIdeal X.L X.ξ x P.R) := by
      apply le_antisymm
      · refine Submodule.span_le.2 fun H hH => ?_
        have h1 : H ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span P.R (Hf ∩ monomialMultipleIdeal X.L X.ξ x P.R) := by rw [← hHf.2 x hx𝒬 P.R hP.memY]; exact hH
        exact mem_span_of_le ((le_adjoin _ _).trans ((le_adjoin _ _).trans (le_centerOn _ _))) h1
      · exact Submodule.span_mono Set.inter_subset_right
    rw [e1]
    exact Submodule.fg_span (hHf.1.subset Set.inter_subset_left)
  have hN : ∀ y ∈ Submodule.span P.centerDilatedAlgebra (monomialMultipleIdeal X.L X.ξ x P.R), ∃ a : P.centerDilatedAlgebra, y - a • h ∈
      Submodule.span P.centerDilatedAlgebra {w | ∃ b ∈ IsLocalRing.maximalIdeal P.centerDilatedAlgebra, ∃ z ∈ Submodule.span P.centerDilatedAlgebra (monomialMultipleIdeal X.L X.ξ x P.R), w = b • z} := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem H hH =>
      obtain ⟨w, hw, hm⟩ := hg.exists_mem_unitFractionAlgebra_div_sub_mem_nonunits hX resA hH
      have hd := sub_mul_div_generator_pow_mem_span hX hP (t := 0) (by omega) hx hk hg.mem hg.unit hH hw hm
      rw [pow_zero, div_one] at hd
      refine ⟨⟨w, P.unitFractionAlgebra_le_centerDilatedAlgebra hw⟩, ?_⟩
      rw [Subalgebra.smul_def, smul_eq_mul]
      refine (Submodule.span_le.2 ?_) hd
      rintro _ ⟨p, hp, H', hH', rfl⟩
      have hpn := LocalData.IsAdapted.idealQuotient_subset_nonunits hX hP hp
      refine subset_span ⟨⟨p, hpn.1⟩, ?_, H', subset_span hH', by rw [Subalgebra.smul_def, smul_eq_mul]⟩
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← isUnitIn_coe_iff_isUnit]
      exact hpn.2
    | zero => exact ⟨0, by rw [zero_smul, sub_zero]; exact Submodule.zero_mem _⟩
    | add y z _ _ hy hz =>
      obtain ⟨a, ha⟩ := hy
      obtain ⟨b, hb⟩ := hz
      exact ⟨a + b, by rw [add_smul, add_sub_add_comm]; exact Submodule.add_mem _ ha hb⟩
    | smul r y _ hy =>
      obtain ⟨a, ha⟩ := hy
      exact ⟨r * a, by rw [mul_smul, ← smul_sub]; exact Submodule.smul_mem _ _ ha⟩
  intro H hH
  obtain ⟨b, hb⟩ := exists_smul_eq_of_fg_of_sub_mem_maximalIdeal_smul hfg hN H (subset_span hH)
  rw [← hb, Subalgebra.smul_def, smul_eq_mul, mul_div_cancel_right₀ _ hh0]
  exact b.2

theorem hIdealGeneratorUnitMultiple [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) : HIdealGeneratorUnitMultiple g := by
  intro X D hD hX Hf hHf P c M co hP c1 hc x hx𝒬 hk h hg
  have hx : x ≠ 0 := (hD.monomialList_subset_monomialsAtPoint x hx𝒬).2.1
  have hgen := div_mem_centerDilatedAlgebra_of_isResidueGenerator hX hHf hP (by omega) c1.resA hx𝒬 hx hk hg
  refine ⟨hgen, ?_⟩
  intro H hH ν hν ū hū hl
  have hξ := hX.isLocalSubalgebra_centerAlgebra
  have hB := hP.isLocalSubalgebra_centerDilatedAlgebra
  have hh0 : h ≠ 0 := fun h0 => hg.unit.2.1 (by rw [h0, zero_div])
  obtain ⟨b, hb, hbl⟩ := exists_lift_mem_centerDilatedAlgebra_of_mem_residueImage hX.res hū.1
  obtain ⟨u, hu, hbu⟩ := c1.resA b hb
  have hul : X.IsLiftOf u ū := hbl.of_sub_mem_nonunits hX.res hbu
  obtain ⟨b', hb', hbl'⟩ := exists_lift_mem_centerDilatedAlgebra_of_mem_residueImage hX.res hū.2.2
  have huu : IsUnitIn P.centerDilatedAlgebra u := by
    have h1 : X.IsLiftOf (u * b') 1 := by
      have := hul.mul hbl'
      rwa [mul_inv_cancel₀ hū.2.1] at this
    have h2 : 1 - u * b' ∈ nonunitsIn P.centerDilatedAlgebra :=
      mem_nonunitsIn_of_le hP.centerDilatedAlgebra_le_centerAlgebra (sub_mem (one_mem _) (mul_mem (P.unitFractionAlgebra_le_centerDilatedAlgebra hu) hb')) ((DilatationContext.IsLiftOf.one X).sub_mem_nonunits hX.res h1)
    have h3 := isUnitIn_sub_of_mem_nonunitsIn hB (isUnitIn_one P.centerDilatedAlgebra) h2
    rw [sub_sub_cancel] at h3
    exact IsUnitIn.of_mul_left h3 (P.unitFractionAlgebra_le_centerDilatedAlgebra hu) hb'
  have he0 : ∀ i, co.e i ≠ 0 := fun i => (c1.e_lift i).2.ne_zero (Units.ne_zero _)
  have hwl : X.IsLiftOf (u * ∏ i, co.e i ^ ν i) (ū * ∏ i, (co.C.e i : X.K') ^ ν i) :=
    hul.mul (DilatationContext.IsLiftOf.prod _ fun i _ => (c1.e_lift i).2.pow _)
  have hw : u * ∏ i, co.e i ^ ν i ∈ P.unitFractionAlgebra := mul_mem hu (prod_mem fun i _ => pow_mem (c1.e_lift i).1 _)
  have hd := sub_mul_div_generator_pow_mem_span hX hP (t := M) (by omega) hx hk hg.mem hg.unit hH hw (hl.sub_mem_nonunits hX.res hwl)
  have hdn : (H - u * (∏ i, co.e i ^ ν i) * h) / P.j ^ M / h ∈ nonunitsIn P.centerDilatedAlgebra := by
    have key : ∀ y ∈ Submodule.span P.centerDilatedAlgebra {f | ∃ p ∈ P.idealQuotient, ∃ H' ∈ monomialMultipleIdeal X.L X.ξ x P.R, f = p * H'}, y / h ∈ nonunitsIn P.centerDilatedAlgebra := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨p, hp, H', hH', rfl⟩ := hy
        rw [mul_div_assoc, mul_comm]
        exact mul_mem_nonunitsIn hB (hgen H' hH') (LocalData.IsAdapted.idealQuotient_subset_nonunits hX hP hp)
      | zero => rw [zero_div]; exact zero_mem_nonunitsIn _
      | add y z _ _ hy hz => rw [add_div]; exact add_mem_nonunitsIn hB hy hz
      | smul r y _ hy =>
        have : (r • y) / h = (r : X.L.FormField) * (y / h) := by rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]
        rw [this]; exact mul_mem_nonunitsIn hB r.2 hy
    exact key _ hd
  have hem : ∀ ν' : Fin co.C.r → ℕ, co.monomial (fun i => (ν' i : ℤ)) = ∏ i, co.e i ^ ν' i := fun ν' => by
    unfold LogCoordChoice.monomial; exact Finset.prod_congr rfl fun i _ => zpow_natCast _ _
  have hEν : (∏ i, co.e i ^ ν i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (he0 i)
  have hEμ : (∏ i, co.e i ^ co.μ i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (he0 i)
  have hv := c1.j_eq
  rw [hem] at hv ⊢
  have h2 : (∏ i, co.e i ^ co.μ i) ^ M = (∏ i, co.e i ^ ν i) * ∏ i, co.e i ^ (co.μ i * M - ν i) := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul, ← pow_add]
    congr 1
    have h3 : ν i ≤ co.μ i * M := (hν i).trans (Nat.le_mul_of_pos_left M (c1.μ_pos i))
    omega
  have h1 : H = u * (∏ i, co.e i ^ ν i) * h + (P.j / (∏ i, co.e i ^ co.μ i) * ∏ i, co.e i ^ co.μ i) ^ M * ((H - u * (∏ i, co.e i ^ ν i) * h) / P.j ^ M) := by
    have := hP.ju.2.1
    rw [div_mul_cancel₀ _ hEμ]; field_simp; ring
  rw [div_mul_eq_add_pow_mul_div H h u _ _ _ _ _ M hh0 hEν h1 h2]
  have hq : (P.j / ∏ i, co.e i ^ co.μ i) ^ M * (∏ i, co.e i ^ (co.μ i * M - ν i)) * ((H - u * (∏ i, co.e i ^ ν i) * h) / P.j ^ M / h) ∈ nonunitsIn P.centerDilatedAlgebra :=
    mul_mem_nonunitsIn hB (mul_mem (pow_mem hv.1 _) (prod_mem fun i _ => pow_mem (P.unitFractionAlgebra_le_centerDilatedAlgebra (c1.e_lift i).1) _)) hdn
  have := isUnitIn_sub_of_mem_nonunitsIn hB huu (neg_mem_nonunitsIn hB hq)
  rwa [sub_neg_eq_add] at this

end Desingularization.SemistableReduction.LevelIdeals.Dilatation
