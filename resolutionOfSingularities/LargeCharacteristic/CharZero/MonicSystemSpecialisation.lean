import LargeCharacteristic.CharZero.MonicSystemExtendVar
import LargeCharacteristic.CharZero.SpecialisationCG
import LargeCharacteristic.CharZero.SpecialisationSettingZero
import LargeCharacteristic.Invariant.Specialization

noncomputable section

universe u

open scoped ENNReal

namespace LargeCharacteristic.CharZero

open MvPowerSeries LimitLemma

section Specialization

variable {N : ℕ} {σ τ ι : Type*} {k κ : Type u} [Fintype σ] [Fintype τ] [Field k] [CharZero k]
  [Field κ] [CharZero κ] (F : MonicSystem (MvPowerSeries σ k) ι)

theorem MonicSystem.specZeroAsm_setup [NeZero N] [Finite ι] (g : Gauge N) (hg : GoodLarge g)
    (hσ : Fintype.card σ + 1 ≤ N) (q : Ideal (MvPowerSeries σ k)) [q.IsPrime]
    (hq : ringKrullDim (MvPowerSeries σ k ⧸ q) = 1) (θ : MvPowerSeries σ k →+* MvPowerSeries τ κ)
    (hθ : (seriesMaximalIdeal τ κ).comap θ = q ∧ ∀ n : ℕ,
      (∀ y : MvPowerSeries τ κ, ∃ a s : MvPowerSeries σ k, s ∉ q ∧
        θ s * y - θ a ∈ seriesMaximalIdeal τ κ ^ n) ∧
      ∀ a : MvPowerSeries σ k, (θ a ∈ seriesMaximalIdeal τ κ ^ n ↔ ∃ s ∉ q, s * a ∈ q ^ n))
    (z : MvPowerSeries σ k) (hz : constantCoeff z = 0)
    (hinj : Function.Injective ((Ideal.Quotient.mk q).comp (specZMap z hz)))
    (hfin : ((Ideal.Quotient.mk q).comp (specZMap z hz)).Finite)
    (hG : ∀ s : σ, ∃ G : Polynomial (PowerSeries k), G.Monic ∧
      (G.map (specZMap z hz)).eval (X s) ∈ q ∧
      (G.derivative.map (specZMap z hz)).eval (X s) ∉ q)
    {c : ι → MvPowerSeries τ κ} {v : Centre τ κ} (hadm : (F.map θ).Admissible c v) :
    ∃ (S : Setting.{u} 0 (Fintype.card σ)) (j₀ : k →+* S.k) (j : MvPowerSeries σ k →+* S.Lam)
      (κc : ι → S.Lam) (c'' : ι → S.BB),
      Function.Bijective (algebraMap (LaurentSeries S.k) S.K') ∧ S.xi = 0 ∧
      (∃ ta : S.Lam ≃+* S.Lam, (∀ a : PowerSeries S.k, ta (C a) = C a) ∧
        j = ta.toRingHom.comp (specLamMap S j₀)) ∧
      (∀ x ∉ q, constantCoeff (S.io (j x)) ≠ 0) ∧
      ((MonicSystem.specTranslate (F.map j) κc).map S.red).IsWeierstrass ∧
      ((MonicSystem.specTranslate (F.map j) κc).map S.io).Admissible c'' S.centre ∧
      (∀ i, S.centre.w i ≤ 1) ∧ g.psi S.centre.w = g.psi v.w ∧
      ((MonicSystem.specTranslate (F.map j) κc).map S.red).inv g = F.inv g := by
  classical
  obtain ⟨S, j₀, j, ζ, hK, hxi, hred₀, hρq, hρu, hℓ, hgen, hta⟩ :=
    specSettingZero_exists q z hz hinj hfin hG
  have : CharZero S.k := CharP.charP_to_charZero S.k
  obtain ⟨β, hβθ, hβm, -⟩ := specUniv_exists q θ hθ (S.io.comp j) hρq hρu
  have hθq : ∀ a ∈ q, θ a ∈ seriesMaximalIdeal τ κ := fun a ha => by
    rw [← hθ.1] at ha
    exact ha
  have hcard₁ : Fintype.card τ + 1 ≤ Fintype.card σ :=
    specParams_card_add_one_le q hq θ hθ.1 (hθ.2 2).1
  set ℓ : S.BB := S.io (C ζ - j z) with hℓdef
  have hgen' : ∀ i, (X i : S.BB) ∈
      Ideal.span ((β.comp θ) '' (q : Set (MvPowerSeries σ k))) ⊔ Ideal.span {ℓ} := by
    intro i
    rw [hβθ, RingHom.coe_comp, Set.image_comp]
    exact hgen i
  have hspan := MonicSystem.specAsm_span_top q θ hθq β hβm v.isParameters hℓ hgen'
  have hcardeq : Fintype.card (Option τ) = Fintype.card (Fin (Fintype.card σ)) := by
    have h1 : Fintype.card (Fin (Fintype.card σ)) ≤ Fintype.card (Option τ) := by
      have h2 := finrank_range_le_card (R := S.K')
        (fun o : Option τ => linearPart (o.elim ℓ fun t => β (v.Y t)))
      have h3 : Module.finrank S.K' (Submodule.span S.K'
          (Set.range fun o : Option τ => linearPart (o.elim ℓ fun t => β (v.Y t)))) =
          Fintype.card (Fin (Fintype.card σ)) := by
        rw [hspan, finrank_top, Module.finrank_fintype_fun_eq_card]
      exact h3 ▸ h2
    rw [Fintype.card_option, Fintype.card_fin] at h1 ⊢
    omega
  let e : Fin (Fintype.card σ) ≃ Option τ := (Fintype.equivOfCardEq hcardeq).symm
  have hli : LinearIndependent S.K'
      (fun o : Option τ => linearPart (o.elim ℓ fun t => β (v.Y t))) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank (by rw [hspan])
      (by rw [hcardeq, Module.finrank_fintype_fun_eq_card])
  have hpar : IsParameters fun i => (e i).elim ℓ fun t => β (v.Y t) := by
    refine ⟨fun i => ?_, hli.comp e e.injective⟩
    rcases h : e i with _ | t
    · simpa [h] using hℓ
    · simpa [h] using hβm _ (v.isParameters.mem_maximalIdeal t)
  set CB := MonicSystem.specCentreB β v ℓ e hpar with hCB
  have hCBw : ∀ i, CB.w i ≤ 1 := by
    intro i
    show (e i).elim 0 (fun t => v.w t) ≤ 1
    rcases e i with _ | t
    · exact zero_le_one
    · exact hadm.1 t
  let S' : Setting.{u} 0 (Fintype.card σ) := { S with centre := CB }
  have hio : S'.io = S.io := by
    have h := Setting.io_isExpansion S'
    exact Setting.isExpansion_eq S ⟨h.apply_C, h.apply_X, h.isIntegral_coeff⟩
      (Setting.io_isExpansion S)
  let F' : MonicSystem S.Lam ι := F.map j
  have hF'io : F'.map S'.io = (F.map θ).map β := by
    simp only [F', MonicSystem.map_map]
    rw [hβθ, hio]
  have hadm' : (F'.map S'.io).Admissible (fun i => β (c i)) S'.centre := by
    rw [hF'io]
    exact MonicSystem.specAsm_admissible_map hadm β CB
      (fun a x hx => MonicSystem.specCentreB_ideal β v ℓ e hpar a hx) hCBw
  choose cb hcb using fun i =>
    reduction_eq_pow_mod_maximalIdeal S' hK hxi F' (fun i => β (c i)) hadm' i
  let κc : ι → S.Lam := fun i => C (PowerSeries.C (R := S.k) (cb i))
  let F'' : MonicSystem S.Lam ι := MonicSystem.specTranslate F' κc
  have hπ : (MvPowerSeries.constantCoeff (σ := Fin (Fintype.card σ)) (R := S.k)).comp S.red =
      (PowerSeries.constantCoeff (R := S.k)).comp MvPowerSeries.constantCoeff := by
    ext x
    simp [Setting.red, MvPowerSeries.constantCoeff_map]
  have hW : (F''.map S'.red).IsWeierstrass := by
    intro i
    show ((Polynomial.taylor (κc i) (F'.f i)).map S.red).map MvPowerSeries.constantCoeff =
      Polynomial.X ^ F'.deg
    rw [Polynomial.map_map, hπ, Polynomial.map_taylor, hcb i]
    simp [κc]
  have hadm'' : (F''.map S'.io).Admissible (fun i => β (c i) - S.io (κc i)) S'.centre := by
    rw [MonicSystem.specTranslate_map, MonicSystem.specTranslate_admissible_iff]
    convert hadm' using 1
    funext i
    simp [hio]
  have hred : F''.map S'.red = MonicSystem.specTranslate ((F.map (MvPowerSeries.map j₀)).map
      (renameEquiv S.k (Fintype.equivFin σ)).toRingEquiv.toRingHom) (fun i => S.red (κc i)) := by
    rw [MonicSystem.specTranslate_map]
    change MonicSystem.specTranslate (F'.map S.red) (fun i => S.red (κc i)) = _
    apply congrArg (fun G => MonicSystem.specTranslate G (fun i => S.red (κc i)))
    simp only [F', MonicSystem.map_map]
    rw [← hred₀]
  have hinv : (F''.map S'.red).inv g = F.inv g := by
    rw [hred, MonicSystem.specTranslate_inv, LargeCharacteristic.MonicSystem.inv_map_ringEquiv _ _ (Fintype.equivFin σ),
      CharZero.MonicSystem.inv_map_of_ringHom F g hg (by omega) j₀]
  refine ⟨S', j₀, j, κc, fun i => β (c i) - S.io (κc i), hK, hxi, hta, fun x hx => ?_, hW, hadm'',
    hCBw, MonicSystem.specCentreB_psi g β v ℓ e hpar (by omega), hinv⟩
  rw [hio]
  exact hρu x hx

theorem MonicSystem.specZeroAsm_inv_le_of_coords [NeZero N] [Finite ι] (g : Gauge N)
    (hg : GoodLarge g) (hσ : Fintype.card σ + 1 ≤ N) (q : Ideal (MvPowerSeries σ k)) [q.IsPrime]
    (hq : ringKrullDim (MvPowerSeries σ k ⧸ q) = 1) (θ : MvPowerSeries σ k →+* MvPowerSeries τ κ)
    (hθ : (seriesMaximalIdeal τ κ).comap θ = q ∧ ∀ n : ℕ,
      (∀ y : MvPowerSeries τ κ, ∃ a s : MvPowerSeries σ k, s ∉ q ∧
        θ s * y - θ a ∈ seriesMaximalIdeal τ κ ^ n) ∧
      ∀ a : MvPowerSeries σ k, (θ a ∈ seriesMaximalIdeal τ κ ^ n ↔ ∃ s ∉ q, s * a ∈ q ^ n))
    (z : MvPowerSeries σ k) (hz : constantCoeff z = 0)
    (hinj : Function.Injective ((Ideal.Quotient.mk q).comp (specZMap z hz)))
    (hfin : ((Ideal.Quotient.mk q).comp (specZMap z hz)).Finite)
    (hG : ∀ s : σ, ∃ G : Polynomial (PowerSeries k), G.Monic ∧
      (G.map (specZMap z hz)).eval (X s) ∈ q ∧
      (G.derivative.map (specZMap z hz)).eval (X s) ∉ q) :
    F.inv g ≤ (F.map θ).inv g := by
  refine le_iInf₂ fun c v => le_iInf fun hadm => ?_
  obtain ⟨S, j₀, j, κc, c'', hK, hxi, -, -, hW, hadm'', -, hpsi, hinv⟩ :=
    CharZero.MonicSystem.specZeroAsm_setup F g hg hσ q hq θ hθ z hz hinj hfin hG hadm
  have hLL : ((MonicSystem.specTranslate (F.map j) κc).map S.red).inv g ≤
      ENNReal.ofReal (g.psi S.centre.w) := by
    rcases reduction_alternative g hg (by omega) S hK hxi _ hW _ hadm'' with
      hlt | ⟨Xc, -, -, -, ĉ, -, -, ⟨V, -, hVw, hVadm⟩, -⟩
    · exact hlt.le
    · exact (((MonicSystem.specTranslate (F.map j) κc).map S.red).inv_le g hVadm).trans_eq
        (by rw [hVw])
  rw [← hinv, ← hpsi]
  exact hLL

omit [CharZero κ] in

theorem MonicSystem.specZeroAsm_reduce (q : Ideal (MvPowerSeries σ k)) [q.IsPrime]
    (hq : ringKrullDim (MvPowerSeries σ k ⧸ q) = 1)
    (θ : MvPowerSeries σ k →+* MvPowerSeries τ κ)
    (hθ : (seriesMaximalIdeal τ κ).comap θ = q ∧ ∀ n : ℕ,
      (∀ y : MvPowerSeries τ κ, ∃ a s : MvPowerSeries σ k, s ∉ q ∧
        θ s * y - θ a ∈ seriesMaximalIdeal τ κ ^ n) ∧
      ∀ a : MvPowerSeries σ k, (θ a ∈ seriesMaximalIdeal τ κ ^ n ↔ ∃ s ∉ q, s * a ∈ q ^ n)) :
    ∃ (α : MvPowerSeries σ k ≃+* MvPowerSeries σ k) (z : MvPowerSeries σ k)
      (hz : constantCoeff z = 0),
      ringKrullDim (MvPowerSeries σ k ⧸ q.comap α.toRingHom) = 1 ∧
      ((seriesMaximalIdeal τ κ).comap (θ.comp α.toRingHom) = q.comap α.toRingHom ∧ ∀ n : ℕ,
        (∀ y : MvPowerSeries τ κ, ∃ a s : MvPowerSeries σ k, s ∉ q.comap α.toRingHom ∧
          (θ.comp α.toRingHom) s * y - (θ.comp α.toRingHom) a ∈ seriesMaximalIdeal τ κ ^ n) ∧
        ∀ a : MvPowerSeries σ k, ((θ.comp α.toRingHom) a ∈ seriesMaximalIdeal τ κ ^ n ↔
          ∃ s ∉ q.comap α.toRingHom, s * a ∈ (q.comap α.toRingHom) ^ n)) ∧
      Function.Injective ((Ideal.Quotient.mk (q.comap α.toRingHom)).comp (specZMap z hz)) ∧
      ((Ideal.Quotient.mk (q.comap α.toRingHom)).comp (specZMap z hz)).Finite ∧
      ∀ s : σ, ∃ G : Polynomial (PowerSeries k), G.Monic ∧
        (G.map (specZMap z hz)).eval (X s) ∈ q.comap α.toRingHom ∧
        (G.derivative.map (specZMap z hz)).eval (X s) ∉ q.comap α.toRingHom := by
  classical
  obtain ⟨α, z, hz, hinj, hfin, hG⟩ := specCG_exists q hq
  set q₁ := q.comap α.toRingHom with hq₁def
  have hq₁map : q₁.map α.toRingHom = q := Ideal.map_comap_of_surjective _ α.surjective q
  have hq₁ : ringKrullDim (MvPowerSeries σ k ⧸ q₁) = 1 := by
    rw [ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv q₁ q α hq₁map.symm), hq]
  have hcm : ∀ I : Ideal (MvPowerSeries σ k), I.comap α.toRingHom = I.map α.symm.toRingHom :=
    fun I => (Ideal.map_symm (f := α)).symm
  have hpow : ∀ n : ℕ, q₁ ^ n = (q ^ n).comap α.toRingHom := fun n => by
    rw [hq₁def, hcm, hcm, Ideal.map_pow]
  refine ⟨α, z, hz, hq₁, ⟨?_, fun n => ⟨fun y => ?_, fun a => ?_⟩⟩, hinj, hfin, hG⟩
  · show Ideal.comap (θ.comp α.toRingHom) _ = Ideal.comap α.toRingHom q
    rw [← Ideal.comap_comap, hθ.1]
  · obtain ⟨a, s, hs, h⟩ := (hθ.2 n).1 y
    refine ⟨α.symm a, α.symm s, ?_, ?_⟩
    · rw [Ideal.mem_comap]
      simpa using hs
    · simpa using h
  · rw [← hq₁def, hpow]
    constructor
    · intro h
      obtain ⟨s, hs, hsa⟩ := ((hθ.2 n).2 (α a)).1 h
      refine ⟨α.symm s, ?_, ?_⟩
      · rw [Ideal.mem_comap]
        simpa using hs
      · rw [Ideal.mem_comap]
        simpa using hsa
    · rintro ⟨s, hs, hsa⟩
      rw [Ideal.mem_comap, map_mul] at hsa
      rw [Ideal.mem_comap] at hs
      exact ((hθ.2 n).2 (α a)).2 ⟨α s, hs, hsa⟩

theorem MonicSystem.sc1_inv_le [NeZero N] [Finite ι] (g : Gauge N) (hg : GoodLarge g)
    (hσ : Fintype.card σ + 1 ≤ N) (q : Ideal (MvPowerSeries σ k)) [q.IsPrime]
    (hq : ringKrullDim (MvPowerSeries σ k ⧸ q) = 1) (θ : MvPowerSeries σ k →+* MvPowerSeries τ κ)
    (hθ : MonicSystem.IsCompletionAtPrime (seriesMaximalIdeal τ κ) q θ) :
    F.inv g ≤ (F.map θ).inv g := by
  obtain ⟨α, z, hz, hq₁, hθ₁, hinj, hfin, hG⟩ := CharZero.MonicSystem.specZeroAsm_reduce q hq θ hθ
  have hF : (F.map α.symm.toRingHom).map (θ.comp α.toRingHom) = F.map θ := by
    rw [MonicSystem.map_map]
    congr 1
    ext x
    simp
  have hFinv : (F.map α.symm.toRingHom).inv g = F.inv g :=
    F.inv_map_ringEquiv α.symm (Equiv.refl σ) g
  rw [← hFinv, ← hF]
  exact CharZero.MonicSystem.specZeroAsm_inv_le_of_coords (F.map α.symm.toRingHom) g hg hσ
    (q.comap α.toRingHom) hq₁ (θ.comp α.toRingHom) hθ₁ z hz hinj hfin hG

end Specialization

end LargeCharacteristic.CharZero

end
