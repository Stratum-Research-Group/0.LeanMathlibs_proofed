import LargeCharacteristic.Invariant.ReductionTranslationBound

noncomputable section

namespace LargeCharacteristic

open Polynomial LimitLemma MonicSystem

theorem reductionTB_exists_roots_fin {K : Type*} [Field K] [IsAlgClosed K] {g : K[X]}
    (hg : g.Monic) : ∃ th : Fin g.natDegree → K, g = ∏ b, (X - C (th b)) := by
  classical
  have hs := IsAlgClosed.splits g
  have hsplit : g = (g.roots.map fun x => X - C x).prod := hs.eq_prod_roots_of_monic hg
  set l := g.roots.toList
  have hcard : l.length = g.natDegree := by
    rw [Multiset.length_toList]
    exact splits_iff_card_roots.1 hs
  refine ⟨fun b => l[(Fin.cast hcard.symm b).1], ?_⟩
  conv_lhs => rw [hsplit, ← Multiset.coe_toList g.roots, Multiset.map_coe, Multiset.prod_coe]
  have h1 : ∏ i : Fin (l.map fun x => X - C x).length, (l.map fun x => X - C x)[i.1] =
      (l.map fun x => X - C x).prod := Fin.prod_univ_getElem _
  rw [← h1]
  refine Fintype.prod_equiv (finCongr (by simp [hcard])) _ _ fun b => ?_
  simp

variable {p m : ℕ} [Fact p.Prime] {ι : Type*}

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

theorem reductionTB_bound (S : Setting p (m + 1)) (hw : ∀ s, 0 < S.centre.w s)
    (F : MonicSystem S.Lam ι) (hW : (F.map S.red).IsWeierstrass) (c : ι → S.BB)
    (hadm : (F.map S.io).Admissible c S.centre) (i : ι) (V : Centre (Fin (m + 1)) S.k)
    (hV : S.Dominates V) (hVw : ∀ s, 0 < V.w s ∧ V.w s ≤ 1) (hΔ : 0 ≤ S.defect V.Y)
    (hbe : ∀ s, (S.ubar (V.Y s)).toReal ≤ V.w s ∧
      V.w s ≤ (S.ubar (V.Y s)).toReal + 2 * S.defect V.Y) (Z : ℝ) (hZ : 0 ≤ Z)
    (ν : RealValuation (RootClosure S.Ser))
    (hν : ∀ a : S.Ser, ν (algebraMap S.Ser (RootClosure S.Ser) a) =
      centreValuation (reductionShift V Z hZ) a)
    (θ : RootClosure S.Ser)
    (hθ : θ ∈ (((F.f i).map S.red).map (algebraMap S.Ser (RootClosure S.Ser))).roots) (a : S.Ser)
    (ha0 : MvPowerSeries.constantCoeff a = 0) (ts : ℝ) (hts0 : 0 < ts) (hts : ts < 1 + Z)
    (hθa : ν (θ - algebraMap S.Ser (RootClosure S.Ser) a) = ts)
    (hmax : ∀ a' : S.Ser, MvPowerSeries.constantCoeff a' = 0 →
      ν (θ - algebraMap S.Ser (RootClosure S.Ser) a') ≤ ts)
    (e : ℕ) (he : F.deg ≤ p ^ e)
    (hlift : ENNReal.ofReal (1 - S.defect V.Y - (F.deg : ℝ) / ((p ^ e : ℕ) : ℝ)) ≤
      (plusSetting S (c i) (reductionConst_isIntegral S F c hadm i)
        (reductionConst_nonunit S F hW c hadm i)).ubar (MvPowerSeries.X 0 - tailEmb S.k (m + 1) a))
    (hLL2 : ∀ (φ : S.Ser ≃ₐ[S.k] S.Ser), (∀ s, φ (V.Y s) = MvPowerSeries.X s) →
      ∃ e' : ℕ, 1 ≤ e' ∧ p ^ e' ∣ F.deg ∧ ∃ A₁ : MvPolynomial (Fin (m + 1)) S.k,
        (∀ d ∈ A₁.support, exponentWeight (fun s => V.w s + Z) d = ((p ^ e' : ℕ) : ℝ) * ts) ∧
        (∀ h : FractionRing (MvPolynomial (Fin (m + 1)) S.k),
          h ^ p ≠ algebraMap (MvPolynomial (Fin (m + 1)) S.k) _ A₁) ∧
        tauDerivation_weightPart (fun s => V.w s + Z) ts ((F.deg : ℝ) * ts)
            ((Polynomial.taylor a ((F.f i).map S.red)).map φ.toRingHom) =
          (Polynomial.X ^ (p ^ e') - Polynomial.C (A₁ : MvPowerSeries (Fin (m + 1)) S.k)) ^
            (F.deg / p ^ e') ∧
        ((((p ^ e' : ℕ) : ℝ) * ts : ℝ) : WithTop ℝ) <
          ν ((θ - algebraMap S.Ser (RootClosure S.Ser) a) ^ (p ^ e') -
            algebraMap S.Ser (RootClosure S.Ser) (φ.symm (A₁ : MvPowerSeries (Fin (m + 1)) S.k))))
    (hroots : ∀ θ₁ ∈ (((F.f i).map S.red).map (algebraMap S.Ser (RootClosure S.Ser))).roots,
      ∀ θ₂ ∈ (((F.f i).map S.red).map (algebraMap S.Ser (RootClosure S.Ser))).roots,
        ((1 + Z : ℝ) : WithTop ℝ) ≤ ν (θ₁ - θ₂)) :
    1 + Z ≤ ts + (4 * S.defect V.Y + 2 * (F.deg : ℝ) / ((p ^ e : ℕ) : ℝ)) / p := by
  classical
  have hp := (Fact.out : p.Prime)
  obtain ⟨φ, hφ⟩ := (isParameters_iff_isStraightenable V.Y).1 V.isParameters
  obtain ⟨e', he', hq, A₁, hA₁w, hA₁p, hwp, hA₁ν⟩ := hLL2 φ hφ
  obtain ⟨Dt, o, hDt, hdA⟩ := reductionTB_exists_derivation S V Z hZ A₁ hA₁p
  set g := Polynomial.taylor a ((F.f i).map S.red) with hg
  have hgm : g.Monic := by
    rw [Monic, hg, leadingCoeff_taylor]
    exact (F.monic i).map _
  have hgdeg : g.natDegree = F.deg := by
    rw [hg, natDegree_taylor, (F.monic i).natDegree_map, F.natDegree_eq i]
  have hgmK : (g.map (algebraMap S.Ser (RootClosure S.Ser))).Monic := hgm.map _
  have hgdegK : (g.map (algebraMap S.Ser (RootClosure S.Ser))).natDegree = F.deg := by
    rw [hgm.natDegree_map, hgdeg]
  obtain ⟨th0, hth0⟩ := reductionTB_exists_roots_fin hgmK
  let th : Fin F.deg → RootClosure S.Ser := fun b => th0 (Fin.cast hgdegK.symm b)
  have hth : g.map (algebraMap S.Ser (RootClosure S.Ser)) = ∏ b, (X - C (th b)) := by
    rw [hth0]
    exact Fintype.prod_equiv (finCongr hgdegK) _ _ fun b => by simp [th]
  have hgroot : ∀ b, (g.map (algebraMap S.Ser (RootClosure S.Ser))).eval (th b) = 0 := by
    intro b
    rw [hth, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ b) (by simp)
  have hshift : ∀ x : RootClosure S.Ser, (g.map (algebraMap S.Ser (RootClosure S.Ser))).eval x =
      (((F.f i).map S.red).map (algebraMap S.Ser (RootClosure S.Ser))).eval
        (x + algebraMap S.Ser (RootClosure S.Ser) a) := by
    intro x
    rw [eval_map, eval_map, hg, taylor_apply, eval₂_comp, eval₂_add, eval₂_X, eval₂_C]
  obtain ⟨b₀, hb₀⟩ : ∃ b₀, th b₀ = θ - algebraMap S.Ser (RootClosure S.Ser) a := by
    have hev : (g.map (algebraMap S.Ser (RootClosure S.Ser))).eval
        (θ - algebraMap S.Ser (RootClosure S.Ser) a) = 0 := by
      rw [hshift, sub_add_cancel]
      exact isRoot_of_mem_roots hθ
    rw [hth, eval_prod, Finset.prod_eq_zero_iff] at hev
    obtain ⟨b₀, -, hb⟩ := hev
    exact ⟨b₀, (sub_eq_zero.1 (by simpa using hb)).symm⟩
  have hfne : ((F.f i).map S.red).map (algebraMap S.Ser (RootClosure S.Ser)) ≠ 0 :=
    (((F.monic i).map _).map _).ne_zero
  have hthb : ∀ b, (ts : WithTop ℝ) ≤ ν (th b) := by
    intro b
    have hmem : th b + algebraMap S.Ser (RootClosure S.Ser) a ∈
        (((F.f i).map S.red).map (algebraMap S.Ser (RootClosure S.Ser))).roots := by
      rw [mem_roots hfne, IsRoot, ← hshift]
      exact hgroot b
    have h1 := hroots _ hmem θ hθ
    have hsplit : th b = (th b + algebraMap S.Ser (RootClosure S.Ser) a - θ) +
        (θ - algebraMap S.Ser (RootClosure S.Ser) a) := by ring
    rw [hsplit]
    refine le_trans (le_min ?_ (le_of_eq hθa.symm)) (AddValuation.map_add _ _ _)
    exact le_trans (WithTop.coe_le_coe.2 hts.le) h1
  set ζ := 4 * S.defect V.Y + 2 * (F.deg : ℝ) / ((p ^ e : ℕ) : ℝ) with hζdef
  have hμpos : (0 : ℝ) < F.deg := by exact_mod_cast F.deg_pos
  have hQpos : (0 : ℝ) < ((p ^ e : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.pos e
  have hζ : 0 < ζ := by
    have : 0 < 2 * (F.deg : ℝ) / ((p ^ e : ℕ) : ℝ) := by positivity
    linarith
  have hthint : ∀ b, IsIntegral S.Ser (th b) := fun b =>
    ⟨g, hgm, by rw [← eval_map]; exact hgroot b⟩
  set A' : Subalgebra S.Ser (RootClosure S.Ser) := Algebra.adjoin S.Ser (Set.range th) with hA'
  set E : IntermediateField (FractionRing S.Ser) (RootClosure S.Ser) :=
    IntermediateField.adjoin (FractionRing S.Ser) (Set.range th) with hE
  have hA'int : ∀ x : A', IsIntegral S.Ser (x : RootClosure S.Ser) := by
    intro x
    have hle : A' ≤ integralClosure S.Ser (RootClosure S.Ser) :=
      Algebra.adjoin_le (by rintro _ ⟨b, rfl⟩; exact hthint b)
    exact hle x.2
  let νA : RealValuation A' := ν.comap A'.val.toRingHom
  have hν0 : ∀ r : S.Ser, 0 ≤ ν (algebraMap S.Ser (RootClosure S.Ser) r) := by
    intro r
    rw [hν, centreValuation_apply, ← centreValuation_toWithTop_zero]
    exact centreValuation_toWithTop_monotone zero_le
  have hnn : ∀ x : A', 0 ≤ νA x := fun x =>
    RealValuation.nonneg_of_isIntegral ν hν0 (hA'int x)
  have hfin : ∀ x : A', x ≠ 0 → νA x ≠ ⊤ := by
    intro x hx
    have hx' : (x : RootClosure S.Ser) ≠ 0 := fun h => hx (Subtype.ext h)
    show ν (x : RootClosure S.Ser) ≠ ⊤
    intro htop
    have h1 : ν ((x : RootClosure S.Ser) * (x : RootClosure S.Ser)⁻¹) = 0 := by
      rw [mul_inv_cancel₀ hx', AddValuation.map_one]
    rw [AddValuation.map_mul, htop, top_add] at h1
    exact WithTop.top_ne_zero h1
  obtain ⟨V0, hV0, hV0fin⟩ := tauDerivation_exists_tauValuation νA hnn hfin (Dt.shift + ζ)
    (by linarith [Dt.shift_nonneg])
  obtain ⟨Vt, hVt0⟩ := rootGaussValue_exists_extension V0 hV0fin
  have hVt : ∀ (G : PowerSeries A') (r : ℝ),
      (r : WithTop ℝ) ≤ Vt (algebraMap (PowerSeries A') _ G) ↔
        ∀ l : ℕ, ((r - l * (Dt.shift + ζ) : ℝ) : WithTop ℝ) ≤
          ν ((PowerSeries.coeff l G : A') : RootClosure S.Ser) := by
    intro G r
    rw [hVt0]
    exact hV0 G r
  obtain ⟨ψ, hψ1, hψ2, hψ3⟩ := tauDerivation_exists_extension (reductionShift V Z hZ)
    (fun s => add_pos_of_pos_of_nonneg (hVw s).1 hZ) Dt φ hφ ζ hζ ν hν g hgm th hth A' hA'
    E hE Vt hVt
  have hlow := reductionTB_lower S hw F hW c hadm i V hV hVw hΔ hbe Z hZ ν hν θ hθ a ha0 ts hts0
    hts hθa hmax e he hlift φ hφ e' he' hq A₁ hA₁w hA₁p hwp hA₁ν Dt o hDt hdA th hth b₀ hb₀ A'
    hA' E hE Vt hVt ψ hψ1 hψ2 hψ3
  have hup := reductionTB_upper S hw F hW c hadm i V hV hVw hΔ hbe Z hZ ν hν θ hθ a ha0 ts hts0
    hts hθa hmax e he hlift φ hφ e' he' hq A₁ hA₁w hA₁p hwp hA₁ν Dt o hDt hdA th hth b₀ hb₀ A'
    hA' E hE Vt hVt ψ hψ1 hψ2 hψ3 hthb
  have hle := WithTop.coe_le_coe.1 (hlow.trans hup)
  have hq0 : ((p ^ e' : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (pow_pos hp.pos e').ne'
  have hdiv : ((F.deg / p ^ e' : ℕ) : ℝ) = (F.deg : ℝ) / ((p ^ e' : ℕ) : ℝ) := Nat.cast_div hq hq0
  rw [hdiv] at hle
  have hqp : (p : ℝ) ≤ ((p ^ e' : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_self_pow (by omega) p
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have h1 : 1 + Z ≤ ts + ζ / ((p ^ e' : ℕ) : ℝ) := by
    have hq' : (0 : ℝ) < ((p ^ e' : ℕ) : ℝ) := lt_of_lt_of_le hp0 hqp
    have : (F.deg : ℝ) * (1 + Z) ≤ (F.deg : ℝ) * (ts + ζ / ((p ^ e' : ℕ) : ℝ)) := by
      calc (F.deg : ℝ) * (1 + Z) ≤ F.deg * ts + F.deg / ((p ^ e' : ℕ) : ℝ) * ζ := hle
        _ = (F.deg : ℝ) * (ts + ζ / ((p ^ e' : ℕ) : ℝ)) := by field_simp
    exact le_of_mul_le_mul_left this hμpos
  have h2 : ζ / ((p ^ e' : ℕ) : ℝ) ≤ ζ / p := div_le_div_of_nonneg_left hζ.le hp0 hqp
  linarith

end LargeCharacteristic

end
