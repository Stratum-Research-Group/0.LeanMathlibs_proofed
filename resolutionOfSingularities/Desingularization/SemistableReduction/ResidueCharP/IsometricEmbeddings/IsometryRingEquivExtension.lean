import Desingularization.SemistableReduction.ResidueCharP.IsometricEmbeddings.TwistRingEquiv
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.ResidueRingEquivLift
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.AbhyankarResidueField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.NearIdentityEmbedding
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.HahnFieldAlgClosed
import Desingularization.SemistableReduction.ResidueCharP.IsometricEmbeddings.CoefficientCalculus
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.IsometricHahnEmbedding
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries (AbhyankarResidueAlgebraic exists_ringEquiv_comp_residue_eq_of_isAlgebraic exists_addMonoidHom_extension_of_divisible)

theorem exists_ringEquiv_coeff_zero_eq_of_isometry (hR : AbhyankarResidueAlgebraic.{u}) (hU : IsUltrametric.{u}) (hRes : CoeffZeroIsResidueHom.{u}) (h01 : ZeroAndOneEqSingle.{u})
    (κ : Type u) [Field κ] [IsAlgClosed κ]
    (k₁ : Subfield κ) (G : AddSubgroup ℝ) (F₁ L : Subfield (RealHahnSeriesField κ))
    (hκ : ∀ n : ℕ, ∃ a : Fin n → κ, AlgebraicIndependent k₁ a) (hF₁ : ∀ x ∈ F₁, x ∈ restrictedSeries G k₁.toSubring)
    (hres : ∀ a ∈ k₁, ∃ x ∈ F₁, ‖x‖ ≤ 1 ∧ x.coeff 0 = a) (hFL : F₁ ≤ L)
    (t : Finset (RealHahnSeriesField κ)) (ht : ∀ x ∈ L, IsAlgebraic (IntermediateField.adjoin F₁ (t : Set (RealHahnSeriesField κ))) x)
    (σ : L →+* RealHahnSeriesField κ) (hσn : ∀ x : L, ‖σ x‖ = ‖(x : RealHahnSeriesField κ)‖) (hσF : ∀ x : L, (x : RealHahnSeriesField κ) ∈ F₁ → σ x = x) :
    ∃ τ : κ ≃+* κ, ∀ x : L, ‖(x : RealHahnSeriesField κ)‖ ≤ 1 → τ ((x : RealHahnSeriesField κ).coeff 0) = (σ x).coeff 0 := by
  classical
  have := hU κ
  let algFL : Algebra F₁ L := (Subfield.inclusion hFL).toAlgebra
  obtain ⟨tL, htL⟩ := isAlgebraic_adjoin_finset_of_le F₁ L hFL t ht
  let w : Valuation L ℝ≥0 := (NormedField.valuation (K := RealHahnSeriesField κ)).comap L.subtype
  obtain ⟨T, hT1, hT⟩ := hR F₁ L w tL htL
  obtain ⟨hr1, hr2, hr3, -⟩ := hRes κ
  have hwle : ∀ x : L, ‖(x : RealHahnSeriesField κ)‖ ≤ 1 → w x ≤ 1 := fun x hx => by
    change ‖(x : RealHahnSeriesField κ)‖₊ ≤ 1
    exact_mod_cast hx
  have hint : ∀ x : w.integer, ‖((x : L) : RealHahnSeriesField κ)‖ ≤ 1 := fun x => by
    have h : ‖((x : L) : RealHahnSeriesField κ)‖₊ ≤ 1 := x.2
    exact_mod_cast h
  have hint2 : ∀ x : w.integer, ‖σ (x : L)‖ ≤ 1 := fun x => by rw [hσn]; exact hint x
  let res₁ : w.integer →+* κ :=
    { toFun := fun x => ((x : L) : RealHahnSeriesField κ).coeff 0
      map_one' := hr3
      map_mul' := fun x y => (hr1 _ _ (hint x) (hint y)).2
      map_zero' := zero_coeff h01 0
      map_add' := fun x y => (hr1 _ _ (hint x) (hint y)).1 }
  let res₂ : w.integer →+* κ :=
    { toFun := fun x => (σ (x : L)).coeff 0
      map_one' := by change (σ (1 : L)).coeff 0 = 1; rw [map_one]; exact hr3
      map_mul' := fun x y => by
        change (σ ((x : L) * (y : L))).coeff 0 = _
        rw [map_mul]; exact (hr1 _ _ (hint2 x) (hint2 y)).2
      map_zero' := by change (σ (0 : L)).coeff 0 = 0; rw [map_zero]; exact zero_coeff h01 0
      map_add' := fun x y => by
        change (σ ((x : L) + (y : L))).coeff 0 = _
        rw [map_add]; exact (hr1 _ _ (hint2 x) (hint2 y)).1 }
  have hlt : ∀ x : w.integer, w (x : L) < 1 → ‖((x : L) : RealHahnSeriesField κ)‖ < 1 := fun x hx => by
    have h : ‖((x : L) : RealHahnSeriesField κ)‖₊ < 1 := hx
    exact_mod_cast h
  obtain ⟨τ, hτ⟩ := exists_ringEquiv_comp_residue_eq_of_isAlgebraic (F := F₁) (L := L) (k := k₁) (κ := κ) w res₁ res₂
    (fun x hx => (hr2 _ (hint x)).2 (hlt x hx)) (fun x hx => (hr2 _ (hint2 x)).2 (by rw [hσn]; exact hlt x hx))
    (fun a => by
      obtain ⟨x, hx, hx1, hxa⟩ := hres a a.2
      exact ⟨⟨x, hx⟩, hwle ⟨x, hFL hx⟩ hx1, hxa⟩)
    (fun γ h => ⟨⟨(γ : RealHahnSeriesField κ).coeff 0, (hF₁ γ γ.2 0).1⟩, rfl⟩)
    (fun γ h => by
      change (σ ⟨γ, hFL γ.2⟩).coeff 0 = (γ : RealHahnSeriesField κ).coeff 0
      rw [hσF _ γ.2])
    T hT1 hT hκ
  exact ⟨τ, fun x hx => hτ ⟨x, hwle x hx⟩⟩

theorem isometryExtendsToRingEquiv : IsometryExtendsToRingEquiv.{u} := by
  have hR := TeichmullerExpansion.TeichmullerSeries.abhyankarResidueAlgebraic.{u}
  have hU := isUltrametric.{u}
  have hRes := coeffZeroIsResidueHom.{u}
  have h01 := zeroAndOneEqSingle.{u}
  have hm := NormCoefficientProperties.leadingCoeffMul.{u}
  have hne := NormCoefficientProperties.coeffOrdNeZero.{u}
  intro κ _ _ k₁ G F₁ L _ _ hκ hF₁ _ hres hFL ⟨t, ht⟩ σ hσn hσF
  classical
  have : IsAlgClosed (RealHahnSeriesField κ) := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.hahnField_isAlgClosed κ
  obtain ⟨τ, hτ⟩ := exists_ringEquiv_coeff_zero_eq_of_isometry hR hU hRes h01 κ k₁ G F₁ L hκ hF₁ hres hFL t ht σ hσn hσF
  set lcH := leadingCoeffMonoidWithZeroHom (κ := κ) h01 hm hne with hlcH
  let Mτ := mapRingEquiv τ
  have hMn : ∀ x, ‖Mτ x‖ = ‖x‖ := norm_ringEquiv_eq_of_coeff_eq_zero_iff Mτ (fun x g => by
    change τ (x.coeff g) = 0 ↔ _
    exact map_eq_zero_iff τ τ.injective)
  have hMsn : ∀ x, ‖Mτ.symm x‖ = ‖x‖ := fun x => by rw [← hMn (Mτ.symm x), Mτ.apply_symm_apply]
  let σ₁ : L →+* RealHahnSeriesField κ := (Mτ.symm : RealHahnSeriesField κ →+* RealHahnSeriesField κ).comp σ
  have hσ₁n : ∀ x : L, ‖σ₁ x‖ = ‖(x : RealHahnSeriesField κ)‖ := fun x => (hMsn _).trans (hσn x)
  have hunit : ∀ u : L, ‖(u : RealHahnSeriesField κ)‖ = 1 → lcH (σ₁ u) = lcH (u : RealHahnSeriesField κ) := by
    intro u hu
    have h1 : (σ₁ u).order = 0 := order_eq_zero_of_norm_eq_one _ ((hσ₁n u).trans hu)
    have h2' : (u : RealHahnSeriesField κ).order = 0 := order_eq_zero_of_norm_eq_one _ hu
    change (σ₁ u).coeff (σ₁ u).order = (u : RealHahnSeriesField κ).coeff (u : RealHahnSeriesField κ).order
    rw [h1, h2']
    change τ.symm ((σ u).coeff 0) = _
    rw [← hτ u hu.le, τ.symm_apply_apply]
  let q : L → κ := fun f => lcH (σ₁ f) / lcH (f : RealHahnSeriesField κ)
  have hlc0 : ∀ x : RealHahnSeriesField κ, x ≠ 0 → lcH x ≠ 0 := fun x hx => hne κ x hx
  have hσ₁0 : ∀ f : L, f ≠ 0 → σ₁ f ≠ 0 := fun f hf => (map_ne_zero σ₁).2 hf
  have hcoe0 : ∀ f : L, f ≠ 0 → (f : RealHahnSeriesField κ) ≠ 0 := fun f hf h => hf (Subtype.ext h)
  have hq0 : ∀ f : L, f ≠ 0 → q f ≠ 0 := fun f hf => div_ne_zero (hlc0 _ (hσ₁0 f hf)) (hlc0 _ (hcoe0 f hf))
  have hqmul : ∀ f f' : L, q (f * f') = q f * q f' := fun f f' => by
    change lcH (σ₁ (f * f')) / lcH ((f : RealHahnSeriesField κ) * (f' : RealHahnSeriesField κ)) = lcH (σ₁ f) / lcH (f : RealHahnSeriesField κ) * (lcH (σ₁ f') / lcH (f' : RealHahnSeriesField κ))
    rw [map_mul, map_mul, map_mul, mul_div_mul_comm]
  have hqn : ∀ f f' : L, f' ≠ 0 → ‖(f : RealHahnSeriesField κ)‖ = ‖(f' : RealHahnSeriesField κ)‖ → q f = q f' := by
    intro f f' hf' hn
    have hu : ‖((f / f' : L) : RealHahnSeriesField κ)‖ = 1 := by
      change ‖(f : RealHahnSeriesField κ) / (f' : RealHahnSeriesField κ)‖ = 1
      rw [norm_div, hn, div_self (norm_ne_zero_iff.2 (hcoe0 f' hf'))]
    have h1 : q (f / f') = 1 := by
      change lcH (σ₁ (f / f')) / lcH ((f / f' : L) : RealHahnSeriesField κ) = 1
      rw [hunit _ hu]
      exact div_self (hlc0 _ (by intro h; rw [h, norm_zero] at hu; exact zero_ne_one hu))
    calc q f = q (f / f' * f') := by rw [div_mul_cancel₀ f hf']
      _ = q f' := by rw [hqmul, h1, one_mul]
  have hne_of : ∀ (f : L) (g : ℝ), ‖(f : RealHahnSeriesField κ)‖ = Real.exp (-g) → f ≠ 0 := fun f g hf h => by
    rw [h] at hf
    change ‖(0 : RealHahnSeriesField κ)‖ = _ at hf
    rw [norm_zero] at hf
    exact (Real.exp_pos _).ne hf
  let Γ : AddSubgroup ℝ :=
    { carrier := {g | ∃ f : L, ‖(f : RealHahnSeriesField κ)‖ = Real.exp (-g)}
      zero_mem' := ⟨1, by change ‖(1 : RealHahnSeriesField κ)‖ = _; simp⟩
      add_mem' := by
        rintro a b ⟨x, hx⟩ ⟨y, hy⟩
        refine ⟨x * y, ?_⟩
        change ‖(x : RealHahnSeriesField κ) * (y : RealHahnSeriesField κ)‖ = _
        rw [norm_mul, hx, hy, ← Real.exp_add]; congr 1; ring
      neg_mem' := by
        rintro a ⟨x, hx⟩
        refine ⟨x⁻¹, ?_⟩
        change ‖(x : RealHahnSeriesField κ)⁻¹‖ = _
        rw [norm_inv, hx, ← Real.exp_neg] }
  have hΓ : ∀ a : Γ, ∃ f : L, ‖(f : RealHahnSeriesField κ)‖ = Real.exp (-(a : ℝ)) := fun a => a.2
  choose fc hfc using hΓ
  have hfc0 : ∀ a, fc a ≠ 0 := fun a => hne_of _ _ (hfc a)
  let c : Γ →+ Additive κˣ := AddMonoidHom.mk'
    (fun a => Additive.ofMul (Units.mk0 (q (fc a)) (hq0 _ (hfc0 a))))
    (fun a b => congrArg Additive.ofMul (Units.ext (by
      change q (fc (a + b)) = q (fc a) * q (fc b)
      rw [← hqmul]
      refine hqn _ _ (mul_ne_zero (hfc0 a) (hfc0 b)) ?_
      change _ = ‖(fc a : RealHahnSeriesField κ) * (fc b : RealHahnSeriesField κ)‖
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
  have hχq : ∀ (f : L) (g : ℝ), ‖(f : RealHahnSeriesField κ)‖ = Real.exp (-g) →
      ((χ (Multiplicative.ofAdd g) : κˣ) : κ) = q f := by
    intro f g hf
    have h1 : c' g = c ⟨g, ⟨f, hf⟩⟩ := hc' ⟨g, ⟨f, hf⟩⟩
    change (((c' g).toMul : κˣ) : κ) = q f
    rw [h1]
    change q (fc ⟨g, ⟨f, hf⟩⟩) = q f
    exact hqn _ _ (hne_of f g hf) ((hfc _).trans hf.symm)
  let Tχ := twistRingEquiv χ
  have hTn : ∀ x, ‖Tχ x‖ = ‖x‖ := norm_ringEquiv_eq_of_coeff_eq_zero_iff Tχ (fun x g => by
    show (twistRingEquiv χ x).coeff g = 0 ↔ _
    rw [twistRingEquiv_coeff]; simp)
  let σ₂ : L →+* RealHahnSeriesField κ := (Tχ.symm : RealHahnSeriesField κ →+* RealHahnSeriesField κ).comp σ₁
  have hclose : ∀ x : L, x ≠ 0 → ‖σ₂ x - x‖ < ‖(x : RealHahnSeriesField κ)‖ := by
    intro x hx
    have hx' : (x : RealHahnSeriesField κ) ≠ 0 := hcoe0 x hx
    have ho1 : (σ₂ x).order = (σ₁ x).order := order_eq_of_coeff_eq_zero_iff _ _ (fun g => by
      show ((twistRingEquiv χ).symm (σ₁ x)).coeff g = 0 ↔ _
      rw [twistRingEquiv_symm_coeff]; simp)
    have hnx : ‖(x : RealHahnSeriesField κ)‖ = Real.exp (-(x : RealHahnSeriesField κ).order) := by rw [RealHahnSeriesField.norm_def, if_neg hx']
    have ho2 : (σ₁ x).order = (x : RealHahnSeriesField κ).order := (ne_zero_and_order_eq_of_norm_eq ((hσ₁n x).trans hnx)).2
    refine (norm_sub_lt_iff_order_eq_and_leadingCoeff_eq (x : RealHahnSeriesField κ) (σ₂ x) hx').2 ⟨(map_ne_zero σ₂).2 hx, ho1.trans ho2, ?_⟩
    have h5 : leadingCoeff (σ₂ x) = (((χ (Multiplicative.ofAdd (x : RealHahnSeriesField κ).order))⁻¹ : κˣ) : κ) * (σ₁ x).coeff (x : RealHahnSeriesField κ).order := by
      show ((twistRingEquiv χ).symm (σ₁ x)).coeff (σ₂ x).order = _
      rw [ho1, ho2, twistRingEquiv_symm_coeff]
    have h6 : (σ₁ x).coeff (x : RealHahnSeriesField κ).order = lcH (σ₁ x) := by
      change _ = (σ₁ x).coeff (σ₁ x).order
      rw [ho2]
    rw [h5, h6, Units.val_inv_eq_inv_val, hχq x _ hnx]
    change (lcH (σ₁ x) / lcH (x : RealHahnSeriesField κ))⁻¹ * lcH (σ₁ x) = lcH (x : RealHahnSeriesField κ)
    have ha := hlc0 _ (hσ₁0 x hx)
    have hb := hlc0 _ hx'
    field_simp
  obtain ⟨ρ, hρ1, hρ2⟩ := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.extendsNearIdentityEmbedding (RealHahnSeriesField κ) (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.hahnField_sphericallyComplete κ) L σ₂ hclose
  refine ⟨ρ.trans (Tχ.trans Mτ), fun x => ?_, fun x => ?_⟩
  · change ‖Mτ (Tχ (ρ x))‖ = ‖x‖
    rw [hMn, hTn]
    by_cases hx : x = 0
    · rw [hx, map_zero]
    · obtain ⟨h1, h2', -⟩ := (norm_sub_lt_iff_order_eq_and_leadingCoeff_eq x (ρ x) hx).1 (hρ1 x hx)
      rw [RealHahnSeriesField.norm_def, RealHahnSeriesField.norm_def, if_neg h1, if_neg hx, h2']
  · change Mτ (Tχ (ρ x)) = σ x
    rw [hρ2]
    change Mτ (Tχ (Tχ.symm (Mτ.symm (σ x)))) = σ x
    rw [Tχ.apply_symm_apply, Mτ.apply_symm_apply]

end Desingularization.SemistableReduction.LevelIdeals.IsometricHahnEmbedding
