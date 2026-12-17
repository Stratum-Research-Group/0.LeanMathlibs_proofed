import LargeCharacteristic.Invariant.SepParamFinite
import LargeCharacteristic.Invariant.SepParamMinpoly
import LargeCharacteristic.Invariant.SepParamClosed
import LargeCharacteristic.Invariant.SepParamStep

noncomputable section

namespace LargeCharacteristic

open IsLocalRing

private theorem sepCore_inv_eq {k : Type*} [Field k] {p : ℕ} (hp : 0 < p) (c : k) (hc : c ≠ 0) :
    c⁻¹ = c ^ (p - 1) * c⁻¹ ^ p := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos hp).symm⟩
  rw [Nat.add_sub_cancel, inv_pow, pow_succ, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hc),
    one_mul]

theorem sepCore_exists {p : ℕ} [Fact p.Prime] {k C : Type*} [Field k] [CharP k p] [CommRing C]
    [IsDomain C] [IsLocalRing C] [IsNoetherianRing C] [IsAdicComplete (maximalIdeal C) C]
    [CharP C p] (hdim : ringKrullDim C = 1) (j₀ : k →+* C)
    (hj₀ : Function.Bijective fun c => residue C (j₀ c)) :
    ∃ Φ : PowerSeries k →+* C, (∀ c, residue C (Φ (PowerSeries.C c)) = residue C (j₀ c)) ∧
      Φ PowerSeries.X ∈ maximalIdeal C ∧ Φ PowerSeries.X ≠ 0 ∧
      ∀ x : C, ∃ G : Polynomial (PowerSeries k), G.Monic ∧ (G.map Φ).eval x = 0 ∧
        (G.derivative.map Φ).eval x ≠ 0 := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos

  have hm : maximalIdeal C ≠ ⊥ := by
    intro h
    have hf : IsField C := (IsLocalRing.isField_iff_maximalIdeal_eq).2 h
    have h0 := ringKrullDim_eq_zero_of_isField hf
    rw [hdim] at h0
    exact one_ne_zero h0
  obtain ⟨z₁, hz₁m, hz₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm

  obtain ⟨Φ₁', ⟨hΦ₁C, hΦ₁X, -⟩, -⟩ := substitution_existsUnique (σ := Unit) j₀ (maximalIdeal C)
    (fun _ => z₁) (fun _ => hz₁m)
  let Φ₁ : PowerSeries k →+* C := Φ₁'
  have hΦ₁C' : ∀ c, Φ₁ (PowerSeries.C c) = j₀ c := fun c => RingHom.congr_fun hΦ₁C c
  have hΦ₁X' : Φ₁ PowerSeries.X = z₁ := hΦ₁X ()
  obtain ⟨hfin₁, hinj₁⟩ := sepFinite_finite_injective hdim Φ₁ (by simpa only [hΦ₁C'] using hj₀)
    (hΦ₁X' ▸ hz₁m) (hΦ₁X' ▸ hz₁0)
  let ι := algebraMap C (FractionRing C)
  have hι : Function.Injective ι := IsFractionRing.injective C (FractionRing C)
  let ρ₁ : LaurentSeries k →+* FractionRing C :=
    IsFractionRing.lift (A := PowerSeries k) (g := ι.comp Φ₁) (hι.comp hinj₁)
  have hρ₁ : ∀ a, ρ₁ (algebraMap (PowerSeries k) (LaurentSeries k) a) = ι (Φ₁ a) := fun a =>
    IsFractionRing.lift_algebraMap _ _
  obtain ⟨B, hB⟩ := exists_isPBasis (p := p) k
  obtain ⟨S, hSB, z, hzm, hz0, θ, hθm, hcl⟩ :=
    sepStep_exists (p := p) hm Φ₁ hfin₁ hinj₁ ρ₁ hρ₁ hB j₀

  let s : B → C := fun b => j₀ b + (if h : (b : k) ∈ S then θ (S.equivFin ⟨b, h⟩) else 0)
  have hs : ∀ b, Ideal.Quotient.mk (maximalIdeal C) (s b) = ((Ideal.Quotient.mk _).comp j₀) b := by
    intro b
    rw [RingHom.comp_apply, Ideal.Quotient.eq]
    simp only [s, add_sub_cancel_left]
    split_ifs
    · exact hθm _
    · exact zero_mem _
  obtain ⟨j, ⟨hjm, hjb⟩, -⟩ := hB.existsUnique_lift (maximalIdeal C) ((Ideal.Quotient.mk _).comp j₀) s hs
  have hjres : ∀ c, residue C (j c) = residue C (j₀ c) := fun c => RingHom.congr_fun hjm c
  have hjS : ∀ i : Fin S.card, j (S.equivFin.symm i) = j₀ (S.equivFin.symm i) + θ i := by
    intro i
    have := hjb ⟨(S.equivFin.symm i : k), hSB (S.equivFin.symm i).2⟩
    rw [this]
    simp only [s, dif_pos (S.equivFin.symm i).2, Subtype.coe_eta, Equiv.apply_symm_apply]
  have hjB : ∀ b : k, b ∈ B → b ∉ S → j b = j₀ b := by
    intro b hb hbS
    have := hjb ⟨b, hb⟩
    rw [this]
    simp only [s, dif_neg hbS, add_zero]

  obtain ⟨Φ₀', ⟨hΦ₀C, hΦ₀X, -⟩, -⟩ := substitution_existsUnique (σ := Unit) j (maximalIdeal C)
    (fun _ => z) (fun _ => hzm)
  let Φ₀ : PowerSeries k →+* C := Φ₀'
  have hΦ₀C' : ∀ c, Φ₀ (PowerSeries.C c) = j c := fun c => RingHom.congr_fun hΦ₀C c
  have hΦ₀X' : Φ₀ PowerSeries.X = z := hΦ₀X ()
  have hΦ₀res : ∀ c, residue C (Φ₀ (PowerSeries.C c)) = residue C (j₀ c) := fun c => by
    rw [hΦ₀C', hjres]
  obtain ⟨hfin₀, hinj₀⟩ := sepFinite_finite_injective hdim Φ₀ (by simpa only [hΦ₀res] using hj₀)
    (hΦ₀X' ▸ hzm) (hΦ₀X' ▸ hz0)
  let ρ₀ : LaurentSeries k →+* FractionRing C :=
    IsFractionRing.lift (A := PowerSeries k) (g := ι.comp Φ₀) (hι.comp hinj₀)
  have hρ₀ : ∀ a, ρ₀ (algebraMap (PowerSeries k) (LaurentSeries k) a) = ι (Φ₀ a) := fun a =>
    IsFractionRing.lift_algebraMap _ _

  set E := Subring.closure (Set.range Φ₀ ∪ Set.range fun c : C => c ^ p) with hE
  let R : Subfield k :=
    { carrier := {c | j₀ c ∈ E}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_mul] at ha hb ⊢
        exact E.mul_mem ha hb
      one_mem' := by simp only [Set.mem_ofPred_eq, map_one]; exact E.one_mem
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢
        exact E.add_mem ha hb
      zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero]; exact E.zero_mem
      neg_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq, map_neg] at ha ⊢
        exact E.neg_mem ha
      inv_mem' := fun c hc => by
        simp only [Set.mem_ofPred_eq] at hc ⊢
        by_cases h0 : c = 0
        · rw [h0, inv_zero, map_zero]; exact E.zero_mem
        · rw [sepCore_inv_eq hp c h0, map_mul, map_pow, map_pow]
          exact E.mul_mem (E.pow_mem hc _)
            (Subring.subset_closure (Or.inr ⟨j₀ c⁻¹, rfl⟩)) }
  have hj₀E : ∀ c ∈ sepCoeffField p B S, j₀ c ∈ E := by
    intro c hc
    have hle : sepCoeffField p B S ≤ R := by
      rw [sepCoeffField, Subfield.closure_le]
      rintro _ (⟨y, rfl⟩ | ⟨hyB, hyS⟩)
      · show j₀ (y ^ p) ∈ E
        rw [map_pow]
        exact Subring.subset_closure (Or.inr ⟨j₀ y, rfl⟩)
      · rename_i y
        show j₀ y ∈ E
        rw [← hjB y hyB hyS, ← hΦ₀C']
        exact Subring.subset_closure (Or.inl ⟨_, rfl⟩)
    exact hle hc

  let _ : Algebra (LaurentSeries k) (FractionRing C) := ρ₀.toAlgebra
  have hadj : IntermediateField.adjoin (LaurentSeries k)
      (Set.range fun x : FractionRing C => x ^ p) = ⊤ := by
    set Fa := IntermediateField.adjoin (LaurentSeries k)
      (Set.range fun x : FractionRing C => x ^ p) with hFa
    have hpow : ∀ y : FractionRing C, y ^ p ∈ Fa := fun y =>
      IntermediateField.subset_adjoin _ _ ⟨y, rfl⟩
    have hΦ₀F : ∀ a, ι (Φ₀ a) ∈ Fa := fun a => by
      rw [← hρ₀]
      exact IntermediateField.algebraMap_mem Fa _
    have hEF : E ≤ Fa.toSubfield.toSubring.comap ι := by
      rw [hE, Subring.closure_le]
      rintro _ (⟨a, rfl⟩ | ⟨c, rfl⟩)
      · exact hΦ₀F a
      · show ι (c ^ p) ∈ Fa
        rw [map_pow]
        exact hpow _
    have key : (⊤ : Subfield (FractionRing C)) ≤ Fa.toSubfield := by
      rw [← hcl, Subfield.closure_le]
      rintro x ((⟨y, rfl⟩ | ⟨g, hg, rfl⟩) | hx)
      · exact hpow y
      · obtain ⟨m', h, hhk, hhp, heq⟩ := sepLaurentField_exists_powerSeries hg
        have hhE : Φ₁ h ∈ E := by
          refine sepClosed_mem (p := p) hdim Φ₀ Φ₁ hfin₀ (hΦ₀X' ▸ hzm) (hΦ₀X' ▸ hz0)
            (hΦ₁X' ▸ hz₁m) h fun n => ?_
          by_cases hpn : p ∣ n
          · obtain ⟨n', rfl⟩ := hpn
            rw [hΦ₁C', hΦ₁X', mul_comm p n', pow_mul]
            exact E.mul_mem (hj₀E _ (hhk _)) (Subring.subset_closure (Or.inr ⟨z₁ ^ n', rfl⟩))
          · rw [hhp n hpn, map_zero, map_zero, zero_mul]
            exact E.zero_mem
        have h1 := congrArg ρ₁ heq
        rw [map_mul, hρ₁, hρ₁, map_pow, hΦ₁X', mul_comm p m', pow_mul, map_pow] at h1
        have hw : ι (z₁ ^ m') ^ p ≠ 0 :=
          pow_ne_zero _ ((map_ne_zero_iff _ hι).2 (pow_ne_zero _ hz₁0))
        rw [(eq_mul_inv_iff_mul_eq₀ hw).2 h1.symm]
        exact Fa.mul_mem (hEF hhE) (Fa.inv_mem (hpow _))
      · rcases Set.mem_insert_iff.1 hx with rfl | ⟨i, rfl⟩
        · rw [← hΦ₀X']
          exact hΦ₀F _
        · show ι (j₀ (S.equivFin.symm i) + θ i) ∈ Fa
          rw [← hjS, ← hΦ₀C']
          exact hΦ₀F _
    exact eq_top_iff.2 fun x _ => key (Subfield.mem_top x)
  exact ⟨Φ₀, hΦ₀res, hΦ₀X' ▸ hzm, hΦ₀X' ▸ hz0,
    fun x => sepMinpoly_exists (p := p) Φ₀ hfin₀ hinj₀ ρ₀ hρ₀ hadj x⟩

end LargeCharacteristic
