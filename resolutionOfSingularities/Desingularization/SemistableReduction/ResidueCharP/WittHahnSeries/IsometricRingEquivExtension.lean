import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.TwistRingEquiv
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.ResidueRingEquivLift
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
namespace TeichmullerSeries

theorem exists_ringEquiv_coeff_zero_map_eq_of_isometric (hR : AbhyankarResidueAlgebraic.{u}) (hU : IsUltrametricDistOfField.{u}) (hRes : ResidueCoeffZeroRingHom.{u}) (h01 : ZeroAndOneEqSingle.{u})
    (p : ℕ) [Fact p.Prime] (e : ℝ) (he : 0 < e) (κ : Type u) [Field κ] [CharP κ p] [PerfectRing κ p] [IsAlgClosed κ]
    [NormedFieldModel p e κ] (k₁ : Subfield κ) (G : AddSubgroup ℝ) (F₁ L : Subfield (TeichmullerSeries p e κ))
    (hκ : ∀ n : ℕ, ∃ a : Fin n → κ, AlgebraicIndependent k₁ a) (hF₁ : ∀ x ∈ F₁, x ∈ coeffSupportSet G k₁.toSubring)
    (hres : ∀ a ∈ k₁, ∃ x ∈ F₁, ‖x‖ ≤ 1 ∧ x.coeff 0 = a) (hFL : F₁ ≤ L)
    (t : Finset (TeichmullerSeries p e κ)) (ht : ∀ x ∈ L, IsAlgebraic (IntermediateField.adjoin F₁ (t : Set (TeichmullerSeries p e κ))) x)
    (σ : L →+* TeichmullerSeries p e κ) (hσn : ∀ x : L, ‖σ x‖ = ‖(x : TeichmullerSeries p e κ)‖) (hσF : ∀ x : L, (x : TeichmullerSeries p e κ) ∈ F₁ → σ x = x) :
    ∃ τ : κ ≃+* κ, ∀ x : L, ‖(x : TeichmullerSeries p e κ)‖ ≤ 1 → τ ((x : TeichmullerSeries p e κ).coeff 0) = (σ x).coeff 0 := by
  classical
  have := hU p e he κ
  let algFL : Algebra F₁ L := (Subfield.inclusion hFL).toAlgebra
  obtain ⟨tL, htL⟩ := exists_finset_isAlgebraic_adjoin_of_le F₁ L hFL t ht
  let w : Valuation L ℝ≥0 := (NormedField.valuation (K := TeichmullerSeries p e κ)).comap L.subtype
  obtain ⟨T, hT1, hT⟩ := hR F₁ L w tL htL
  obtain ⟨hr1, hr2, hr3, -⟩ := hRes p e he κ
  have hwle : ∀ x : L, ‖(x : TeichmullerSeries p e κ)‖ ≤ 1 → w x ≤ 1 := fun x hx => by
    change ‖(x : TeichmullerSeries p e κ)‖₊ ≤ 1
    exact_mod_cast hx
  have hint : ∀ x : w.integer, ‖((x : L) : TeichmullerSeries p e κ)‖ ≤ 1 := fun x => by
    have h : ‖((x : L) : TeichmullerSeries p e κ)‖₊ ≤ 1 := x.2
    exact_mod_cast h
  have hint2 : ∀ x : w.integer, ‖σ (x : L)‖ ≤ 1 := fun x => by rw [hσn]; exact hint x
  let res₁ : w.integer →+* κ :=
    { toFun := fun x => ((x : L) : TeichmullerSeries p e κ).coeff 0
      map_one' := hr3
      map_mul' := fun x y => (hr1 _ _ (hint x) (hint y)).2
      map_zero' := zero_coeff h01 he 0
      map_add' := fun x y => (hr1 _ _ (hint x) (hint y)).1 }
  let res₂ : w.integer →+* κ :=
    { toFun := fun x => (σ (x : L)).coeff 0
      map_one' := by change (σ (1 : L)).coeff 0 = 1; rw [map_one]; exact hr3
      map_mul' := fun x y => by
        change (σ ((x : L) * (y : L))).coeff 0 = _
        rw [map_mul]; exact (hr1 _ _ (hint2 x) (hint2 y)).2
      map_zero' := by change (σ (0 : L)).coeff 0 = 0; rw [map_zero]; exact zero_coeff h01 he 0
      map_add' := fun x y => by
        change (σ ((x : L) + (y : L))).coeff 0 = _
        rw [map_add]; exact (hr1 _ _ (hint2 x) (hint2 y)).1 }
  have hlt : ∀ x : w.integer, w (x : L) < 1 → ‖((x : L) : TeichmullerSeries p e κ)‖ < 1 := fun x hx => by
    have h : ‖((x : L) : TeichmullerSeries p e κ)‖₊ < 1 := hx
    exact_mod_cast h
  obtain ⟨τ, hτ⟩ := exists_ringEquiv_comp_residue_eq_of_isAlgebraic (F := F₁) (L := L) (k := k₁) (κ := κ) w res₁ res₂
    (fun x hx => (hr2 _ (hint x)).2 (hlt x hx)) (fun x hx => (hr2 _ (hint2 x)).2 (by rw [hσn]; exact hlt x hx))
    (fun a => by
      obtain ⟨x, hx, hx1, hxa⟩ := hres a a.2
      exact ⟨⟨x, hx⟩, hwle ⟨x, hFL hx⟩ hx1, hxa⟩)
    (fun γ h => ⟨⟨(γ : TeichmullerSeries p e κ).coeff 0, (hF₁ γ γ.2 0).1⟩, rfl⟩)
    (fun γ h => by
      change (σ ⟨γ, hFL γ.2⟩).coeff 0 = (γ : TeichmullerSeries p e κ).coeff 0
      rw [hσF _ γ.2])
    T hT1 hT hκ
  exact ⟨τ, fun x hx => hτ ⟨x, hwle x hx⟩⟩

theorem exists_isometric_ringEquiv_extending_of_coeffZeroRingHom (hR : AbhyankarResidueAlgebraic.{u}) (hU : IsUltrametricDistOfField.{u}) (hRes : ResidueCoeffZeroRingHom.{u}) (h01 : ZeroAndOneEqSingle.{u}) (hm : TeichmullerNormProperties.LcMul.{u})
    (hne : TeichmullerNormProperties.CoeffOrderNeZero.{u}) (h2 : MapIsRingHom.{u}) (hTw : TwistIsRingHom.{u}) (h3 : ExistsRingEquivExtendingNearIdentity.{u}) (hF2 : SphericallyCompleteOfField.{u}) (hF3 : IsAlgClosedOfIsAlgClosed.{u})
    (hcl : TeichmullerNormProperties.NormSubLtNormIffOrdEqLcEq.{u}) (hnp : TeichmullerNormProperties.NormPrimeEqExpNeg.{u}) : ExistsIsometricRingEquivExtending.{u} := by
  intro p _ e he κ _ _ _ _ _ k₁ G F₁ L _ _ hκ hF₁ _ hres hFL ⟨t, ht⟩ σ hσn hσF
  classical
  have := hU p e he κ
  have := hF3 p e he κ
  obtain ⟨τ, hτ⟩ := exists_ringEquiv_coeff_zero_map_eq_of_isometric hR hU hRes h01 p e he κ k₁ G F₁ L hκ hF₁ hres hFL t ht σ hσn hσF
  set lcH := leadingCoeffHom (p := p) (e := e) (κ := κ) h01 hm hne he with hlcH
  let Mτ := mapCoeffRingEquiv (p := p) (e := e) h2 he τ
  have hMn : ∀ x, ‖Mτ x‖ = ‖x‖ := norm_ringEquiv_apply_of_coeff_eq_zero_iff Mτ (fun x g => by
    change τ (x.coeff g) = 0 ↔ _
    exact map_eq_zero_iff τ τ.injective)
  have hMsn : ∀ x, ‖Mτ.symm x‖ = ‖x‖ := fun x => by rw [← hMn (Mτ.symm x), Mτ.apply_symm_apply]
  let σ₁ : L →+* TeichmullerSeries p e κ := (Mτ.symm : TeichmullerSeries p e κ →+* TeichmullerSeries p e κ).comp σ
  have hσ₁n : ∀ x : L, ‖σ₁ x‖ = ‖(x : TeichmullerSeries p e κ)‖ := fun x => (hMsn _).trans (hσn x)
  have hunit : ∀ u : L, ‖(u : TeichmullerSeries p e κ)‖ = 1 → lcH (σ₁ u) = lcH (u : TeichmullerSeries p e κ) := by
    intro u hu
    have h1 : (σ₁ u).order = 0 := order_eq_zero_of_norm_eq_one _ ((hσ₁n u).trans hu)
    have h2' : (u : TeichmullerSeries p e κ).order = 0 := order_eq_zero_of_norm_eq_one _ hu
    change (σ₁ u).coeff (σ₁ u).order = (u : TeichmullerSeries p e κ).coeff (u : TeichmullerSeries p e κ).order
    rw [h1, h2']
    change τ.symm ((σ u).coeff 0) = _
    rw [← hτ u hu.le, τ.symm_apply_apply]
  let q : L → κ := fun f => lcH (σ₁ f) / lcH (f : TeichmullerSeries p e κ)
  have hlc0 : ∀ x : TeichmullerSeries p e κ, x ≠ 0 → lcH x ≠ 0 := fun x hx => hne p e he κ x hx
  have hσ₁0 : ∀ f : L, f ≠ 0 → σ₁ f ≠ 0 := fun f hf => (map_ne_zero σ₁).2 hf
  have hcoe0 : ∀ f : L, f ≠ 0 → (f : TeichmullerSeries p e κ) ≠ 0 := fun f hf h => hf (Subtype.ext h)
  have hq0 : ∀ f : L, f ≠ 0 → q f ≠ 0 := fun f hf => div_ne_zero (hlc0 _ (hσ₁0 f hf)) (hlc0 _ (hcoe0 f hf))
  have hqmul : ∀ f f' : L, q (f * f') = q f * q f' := fun f f' => by
    change lcH (σ₁ (f * f')) / lcH ((f : TeichmullerSeries p e κ) * (f' : TeichmullerSeries p e κ)) = lcH (σ₁ f) / lcH (f : TeichmullerSeries p e κ) * (lcH (σ₁ f') / lcH (f' : TeichmullerSeries p e κ))
    rw [map_mul, map_mul, map_mul, mul_div_mul_comm]
  have hqn : ∀ f f' : L, f' ≠ 0 → ‖(f : TeichmullerSeries p e κ)‖ = ‖(f' : TeichmullerSeries p e κ)‖ → q f = q f' := by
    intro f f' hf' hn
    have hu : ‖((f / f' : L) : TeichmullerSeries p e κ)‖ = 1 := by
      change ‖(f : TeichmullerSeries p e κ) / (f' : TeichmullerSeries p e κ)‖ = 1
      rw [norm_div, hn, div_self (norm_ne_zero_iff.2 (hcoe0 f' hf'))]
    have h1 : q (f / f') = 1 := by
      change lcH (σ₁ (f / f')) / lcH ((f / f' : L) : TeichmullerSeries p e κ) = 1
      rw [hunit _ hu]
      exact div_self (hlc0 _ (by intro h; rw [h, norm_zero] at hu; exact zero_ne_one hu))
    calc q f = q (f / f' * f') := by rw [div_mul_cancel₀ f hf']
      _ = q f' := by rw [hqmul, h1, one_mul]
  have hne_of : ∀ (f : L) (g : ℝ), ‖(f : TeichmullerSeries p e κ)‖ = Real.exp (-g) → f ≠ 0 := fun f g hf h => by
    rw [h] at hf
    change ‖(0 : TeichmullerSeries p e κ)‖ = _ at hf
    rw [norm_zero] at hf
    exact (Real.exp_pos _).ne hf
  let Γ : AddSubgroup ℝ :=
    { carrier := {g | ∃ f : L, ‖(f : TeichmullerSeries p e κ)‖ = Real.exp (-g)}
      zero_mem' := ⟨1, by change ‖(1 : TeichmullerSeries p e κ)‖ = _; simp⟩
      add_mem' := by
        rintro a b ⟨x, hx⟩ ⟨y, hy⟩
        refine ⟨x * y, ?_⟩
        change ‖(x : TeichmullerSeries p e κ) * (y : TeichmullerSeries p e κ)‖ = _
        rw [norm_mul, hx, hy, ← Real.exp_add]; congr 1; ring
      neg_mem' := by
        rintro a ⟨x, hx⟩
        refine ⟨x⁻¹, ?_⟩
        change ‖(x : TeichmullerSeries p e κ)⁻¹‖ = _
        rw [norm_inv, hx, ← Real.exp_neg] }
  have hΓ : ∀ a : Γ, ∃ f : L, ‖(f : TeichmullerSeries p e κ)‖ = Real.exp (-(a : ℝ)) := fun a => a.2
  choose fc hfc using hΓ
  have hfc0 : ∀ a, fc a ≠ 0 := fun a => hne_of _ _ (hfc a)
  let c : Γ →+ Additive κˣ := AddMonoidHom.mk'
    (fun a => Additive.ofMul (Units.mk0 (q (fc a)) (hq0 _ (hfc0 a))))
    (fun a b => congrArg Additive.ofMul (Units.ext (by
      change q (fc (a + b)) = q (fc a) * q (fc b)
      rw [← hqmul]
      refine hqn _ _ (mul_ne_zero (hfc0 a) (hfc0 b)) ?_
      change _ = ‖(fc a : TeichmullerSeries p e κ) * (fc b : TeichmullerSeries p e κ)‖
      rw [norm_mul, hfc, hfc, hfc, ← Real.exp_add]; congr 1; push_cast; ring)))
  have hdiv : ∀ (x : κˣ) (n : ℕ), 0 < n → ∃ y, y ^ n = x := fun x n hn => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (x : κ) hn
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow hn.ne'] at hz
      exact x.ne_zero hz.symm
    exact ⟨Units.mk0 z hz0, Units.ext hz⟩
  obtain ⟨c', hc'⟩ := exists_addMonoidHom_extension_of_divisible hdiv Γ c
  let χ : Multiplicative ℝ →* κˣ :=
    { toFun := fun x => (c' x.toAdd).toMul
      map_one' := by rw [toAdd_one, map_zero]; rfl
      map_mul' := fun x y => by rw [toAdd_mul, map_add]; rfl }
  have hχq : ∀ (f : L) (g : ℝ), ‖(f : TeichmullerSeries p e κ)‖ = Real.exp (-g) →
      ((χ (Multiplicative.ofAdd g) : κˣ) : κ) = q f := by
    intro f g hf
    have h1 : c' g = c ⟨g, ⟨f, hf⟩⟩ := hc' ⟨g, ⟨f, hf⟩⟩
    change (((c' g).toMul : κˣ) : κ) = q f
    rw [h1]
    change q (fc ⟨g, ⟨f, hf⟩⟩) = q f
    exact hqn _ _ (hne_of f g hf) ((hfc _).trans hf.symm)
  have hpc : (((p : L)) : TeichmullerSeries p e κ) = (p : TeichmullerSeries p e κ) := map_natCast L.subtype p
  have hpn : ‖(((p : L)) : TeichmullerSeries p e κ)‖ = Real.exp (-e) := by rw [hpc]; exact hnp p e he κ
  have hχe : χ (Multiplicative.ofAdd e) = 1 := Units.ext (by
    rw [hχq (p : L) e hpn]
    change lcH (σ₁ (p : L)) / lcH (((p : L)) : TeichmullerSeries p e κ) = 1
    rw [map_natCast, hpc]
    exact div_self (hlc0 _ (by rw [← hpc]; exact hcoe0 _ (hne_of _ _ hpn))))
  let Tχ := twistRingEquiv (p := p) (e := e) hTw he χ hχe
  have hTn : ∀ x, ‖Tχ x‖ = ‖x‖ := norm_ringEquiv_apply_of_coeff_eq_zero_iff Tχ (fun x g => by
    change x.coeff g * ((χ (Multiplicative.ofAdd g) : κˣ) : κ) = 0 ↔ _
    simp)
  let σ₂ : L →+* TeichmullerSeries p e κ := (Tχ.symm : TeichmullerSeries p e κ →+* TeichmullerSeries p e κ).comp σ₁
  have hclose : ∀ x : L, x ≠ 0 → ‖σ₂ x - x‖ < ‖(x : TeichmullerSeries p e κ)‖ := by
    intro x hx
    have hx' : (x : TeichmullerSeries p e κ) ≠ 0 := hcoe0 x hx
    have ho1 : (σ₂ x).order = (σ₁ x).order := order_eq_of_coeff_eq_zero_iff _ _ (fun g => by
      change (σ₁ x).coeff g * (((χ (Multiplicative.ofAdd g))⁻¹ : κˣ) : κ) = 0 ↔ _
      simp)
    have hnx : ‖(x : TeichmullerSeries p e κ)‖ = Real.exp (-(x : TeichmullerSeries p e κ).order) := by rw [NormedFieldModel.norm_def, if_neg hx']
    have ho2 : (σ₁ x).order = (x : TeichmullerSeries p e κ).order := (ne_zero_and_order_eq_of_norm_eq_exp ((hσ₁n x).trans hnx)).2
    refine (hcl p e he κ (x : TeichmullerSeries p e κ) (σ₂ x) hx').2 ⟨(map_ne_zero σ₂).2 hx, ho1.trans ho2, ?_⟩
    have h5 : (σ₂ x).leadingCoeff = (σ₁ x).coeff (x : TeichmullerSeries p e κ).order *
        (((χ (Multiplicative.ofAdd (x : TeichmullerSeries p e κ).order))⁻¹ : κˣ) : κ) := by
      change (σ₂ x).coeff (σ₂ x).order = _
      rw [ho1, ho2]; rfl
    have h6 : (σ₁ x).coeff (x : TeichmullerSeries p e κ).order = lcH (σ₁ x) := by
      change _ = (σ₁ x).coeff (σ₁ x).order
      rw [ho2]
    rw [h5, h6, Units.val_inv_eq_inv_val, hχq x _ hnx]
    change lcH (σ₁ x) * (lcH (σ₁ x) / lcH (x : TeichmullerSeries p e κ))⁻¹ = lcH (x : TeichmullerSeries p e κ)
    have ha := hlc0 _ (hσ₁0 x hx)
    have hb := hlc0 _ hx'
    field_simp
  obtain ⟨ρ, hρ1, hρ2⟩ := h3 (TeichmullerSeries p e κ) (hF2 p e he κ) L σ₂ hclose
  refine ⟨ρ.trans (Tχ.trans Mτ), fun x => ?_, fun x => ?_⟩
  · change ‖Mτ (Tχ (ρ x))‖ = ‖x‖
    rw [hMn, hTn]
    by_cases hx : x = 0
    · rw [hx, map_zero]
    · obtain ⟨h1, h2', -⟩ := (hcl p e he κ x (ρ x) hx).1 (hρ1 x hx)
      rw [NormedFieldModel.norm_def, NormedFieldModel.norm_def, if_neg h1, if_neg hx, h2']
  · change Mτ (Tχ (ρ x)) = σ x
    rw [hρ2]
    change Mτ (Tχ (Tχ.symm (Mτ.symm (σ x)))) = σ x
    rw [Tχ.apply_symm_apply, Mτ.apply_symm_apply]

end TeichmullerSeries
end Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
