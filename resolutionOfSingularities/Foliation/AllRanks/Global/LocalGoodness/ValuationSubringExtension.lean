import Foliation.AllRanks.Global.LocalGoodness.PrimeOverInEtaleTensor

universe u

namespace Foliation.AllRanks.Global.LocalGoodness

open InvariantIdeals TensorProduct

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def valuationSubalgebraOfIntermediateField (K' : IntermediateField k E) (μ : AddValuation K' (WithTop ℤ))
    (htriv : ∀ c : k, c ≠ 0 → μ (algebraMap k K' c) = 0) : Subalgebra k E where
  carrier := valuationRingIn K' μ
  mul_mem' := valuationRingIn_mul K' μ
  add_mem' := valuationRingIn_add K' μ
  algebraMap_mem' c := by
    by_cases hc : c = 0
    · rw [hc, map_zero]; exact valuationRingIn_zero K' μ
    · refine ⟨K'.algebraMap_mem c, ?_⟩
      show 0 ≤ μ (algebraMap k K' c)
      rw [htriv c hc]

def valuationMaximalIdeal (K' : IntermediateField k E) (μ : AddValuation K' (WithTop ℤ))
    (htriv : ∀ c : k, c ≠ 0 → μ (algebraMap k K' c) = 0) : Ideal (valuationSubalgebraOfIntermediateField K' μ htriv) where
  carrier := {o | (o : E) ∈ valuationMaximalIdealIn K' μ}
  add_mem' {a b} ha hb := by
    obtain ⟨ha1, ha2⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    refine ⟨K'.add_mem ha1 hb1, lt_of_lt_of_le (lt_min ha2 hb2) ?_⟩
    have := μ.map_add ⟨a, ha1⟩ ⟨b, hb1⟩
    exact this
  zero_mem' := ⟨K'.zero_mem, by
    show (0 : WithTop ℤ) < μ 0
    rw [AddValuation.map_zero]; exact WithTop.coe_lt_top 0⟩
  smul_mem' c o ho := by
    obtain ⟨ho1, ho2⟩ := ho
    obtain ⟨hc1, hc2⟩ := c.2
    refine ⟨K'.mul_mem hc1 ho1, ?_⟩
    have e : (⟨(c : E) * (o : E), K'.mul_mem hc1 ho1⟩ : K') = ⟨c, hc1⟩ * ⟨o, ho1⟩ := rfl
    show 0 < μ ⟨(c : E) * (o : E), _⟩
    rw [e, AddValuation.map_mul]
    exact lt_of_lt_of_le ho2 (le_add_of_nonneg_left hc2)

theorem valuationMaximalIdeal_isMaximal (K' : IntermediateField k E) (μ : AddValuation K' (WithTop ℤ))
    (htriv : ∀ c : k, c ≠ 0 → μ (algebraMap k K' c) = 0) : (valuationMaximalIdeal K' μ htriv).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h => ?_, fun J x hIJ hx hxJ => ?_⟩
  · obtain ⟨h1, h2⟩ := h
    have : (⟨((1 : valuationSubalgebraOfIntermediateField K' μ htriv) : E), h1⟩ : K') = 1 := rfl
    rw [this, AddValuation.map_one] at h2
    exact lt_irrefl _ h2
  · obtain ⟨hx1, hx2⟩ := x.2
    have hx0 : μ ⟨x, hx1⟩ = 0 := le_antisymm (not_lt.1 fun hlt => hx ⟨hx1, hlt⟩) hx2
    have hxne : (x : E) ≠ 0 := by
      intro h0
      have : (⟨(x : E), hx1⟩ : K') = 0 := Subtype.ext h0
      rw [this, AddValuation.map_zero] at hx0
      exact WithTop.top_ne_zero hx0
    have hinv : (x : E)⁻¹ ∈ valuationSubalgebraOfIntermediateField K' μ htriv := by
      refine ⟨K'.inv_mem hx1, ?_⟩
      have e : (⟨(x : E)⁻¹, K'.inv_mem hx1⟩ : K') = (⟨x, hx1⟩ : K')⁻¹ := rfl
      rw [e, AddValuation.map_inv, hx0, neg_zero]
    have h1 : (⟨(x : E)⁻¹, hinv⟩ : valuationSubalgebraOfIntermediateField K' μ htriv) * x = 1 := Subtype.ext (inv_mul_cancel₀ hxne)
    rw [← h1]
    exact J.mul_mem_left _ hxJ

theorem exists_mul_eq_of_mem_localSubring_ofPrime {L : Type*} [Field L] (A : Subring L) (P : Ideal A) [P.IsPrime] {y : L}
    (hy : y ∈ (LocalSubring.ofPrime A P).toSubring) : ∃ a s : A, s ∉ P ∧ (a : L) = (s : L) * y := by
  obtain ⟨z, rfl⟩ := hy
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (S := Localization.AtPrime P) P.primeCompl z
  refine ⟨a, s, s.2, ?_⟩
  exact (IsLocalization.lift_mk'_spec (M := P.primeCompl) (S := Localization.AtPrime P) (P := L) (g := A.subtype) _ _ _ _).1 rfl

set_option maxHeartbeats 1000000 in

theorem exists_valuationSubring_extending_of_isEtaleInclusion {C' Cc : Subalgebra k E} (h : C' ≤ Cc) (het : IsEtaleInclusion h)
    (μ : AddValuation (fractionFieldIn C') (WithTop ℤ)) (htriv : ∀ c : k, c ≠ 0 → μ (algebraMap k (fractionFieldIn C') c) = 0)
    (hC' : ∀ x ∈ C', x ∈ valuationRingIn (fractionFieldIn C') μ) (Q : Ideal Cc) [Q.IsPrime]
    (hQc : ∀ a ∈ C', ((∃ ha : a ∈ Cc, (⟨a, ha⟩ : Cc) ∈ Q) ↔ a ∈ valuationMaximalIdealIn (fractionFieldIn C') μ)) :
    ∃ V : ValuationSubring (fractionFieldIn Cc),
      (∀ x (hx : x ∈ Cc), (⟨x, IntermediateField.subset_adjoin k _ hx⟩ : fractionFieldIn Cc) ∈ V) ∧
      ∀ x : fractionFieldIn C', (IntermediateField.inclusion (fractionFieldIn_le_of_le h) x ∈ V ↔ 0 ≤ μ x) := by
  set O := valuationSubalgebraOfIntermediateField (fractionFieldIn C') μ htriv with hOdef
  have hO : C' ≤ O := fun x hx => hC' x hx
  have hOL : ∀ x ∈ O, x ∈ fractionFieldIn C' := fun x hx => hx.1
  haveI := valuationMaximalIdeal_isMaximal (fractionFieldIn C') μ htriv
  have hmQ : (valuationMaximalIdeal (fractionFieldIn C') μ htriv).comap (Subalgebra.inclusion hO).toRingHom =
      Q.comap (Subalgebra.inclusion h).toRingHom := by
    ext c
    rw [Ideal.mem_comap, Ideal.mem_comap]
    show (c : E) ∈ valuationMaximalIdealIn (fractionFieldIn C') μ ↔ Subalgebra.inclusion h c ∈ Q
    rw [← hQc c c.2]
    exact ⟨fun ⟨_, hq⟩ => hq, fun hq => ⟨h c.2, hq⟩⟩
  obtain ⟨B, hOB, hCB, hfrac, q, hq, hqm⟩ := exists_prime_over_in_tensor_of_isEtaleInclusion hO h hOL het _ Q hmQ

  let Bs : Subring (fractionFieldIn Cc) := B.toSubring.comap (fractionFieldIn Cc).val.toRingHom
  let φ : Bs →+* B :=
    { toFun := fun x => ⟨(x : fractionFieldIn Cc), x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  haveI : (q.comap φ).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨V, hV⟩ := (LocalSubring.ofPrime Bs (q.comap φ)).exists_le_valuationSubring
  obtain ⟨hsub, hloc⟩ := LocalSubring.le_def.1 hV
  have hBV : ∀ y : fractionFieldIn Cc, (y : E) ∈ B → y ∈ V := fun y hy =>
    hsub (LocalSubring.le_ofPrime Bs (q.comap φ) (show y ∈ Bs from hy))
  refine ⟨V, fun x hx => hBV _ (hCB hx), fun x => ⟨fun hxV => ?_, fun hx => hBV _ (hOB ⟨x.2, hx⟩)⟩⟩
  by_contra hneg
  set y := IntermediateField.inclusion (fractionFieldIn_le_of_le h) x with hy
  have hx0 : x ≠ 0 := fun h0 => hneg (by rw [h0, AddValuation.map_zero]; exact le_top)
  have hy0 : y ≠ 0 := fun h0 => hx0 (by
    apply Subtype.ext
    have := congrArg (fun z : fractionFieldIn Cc => (z : E)) h0
    simpa [hy] using this)

  have hμinv : 0 < μ x⁻¹ := by
    have hxt : μ x ≠ ⊤ := by rwa [Ne, AddValuation.top_iff]
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 hxt
    have hn' : n < 0 := by
      have := lt_of_not_ge hneg
      rw [← hn] at this
      exact_mod_cast this
    rw [AddValuation.map_inv, ← hn]
    have e : -((n : WithTop ℤ)) = ((-n : ℤ) : WithTop ℤ) := rfl
    rw [e]
    exact_mod_cast neg_pos.2 hn'
  have hxinvO : ((x⁻¹ : fractionFieldIn C') : E) ∈ O := ⟨(x⁻¹).2, le_of_lt hμinv⟩
  have hxinvm : (⟨_, hxinvO⟩ : O) ∈ valuationMaximalIdeal (fractionFieldIn C') μ htriv := ⟨(x⁻¹).2, hμinv⟩
  have hyinvB : ((y⁻¹ : fractionFieldIn Cc) : E) ∈ B := by
    have : ((y⁻¹ : fractionFieldIn Cc) : E) = ((x⁻¹ : fractionFieldIn C') : E) := by simp [hy]
    rw [this]; exact hOB hxinvO
  have hyinvq : φ ⟨y⁻¹, hyinvB⟩ ∈ q := by
    have := (hqm ⟨_, hxinvO⟩).2 hxinvm
    have e : φ ⟨y⁻¹, hyinvB⟩ = Subalgebra.inclusion hOB ⟨_, hxinvO⟩ := by
      apply Subtype.ext; simp [φ, hy]
    rw [e]; exact this

  have hyinvL : y⁻¹ ∈ (LocalSubring.ofPrime Bs (q.comap φ)).toSubring :=
    LocalSubring.le_ofPrime Bs (q.comap φ) (show y⁻¹ ∈ Bs from hyinvB)
  have hunitV : IsUnit (Subring.inclusion hsub ⟨y⁻¹, hyinvL⟩) := by
    refine isUnit_iff_exists_inv.2 ⟨⟨y, hxV⟩, Subtype.ext ?_⟩
    show y⁻¹ * y = 1
    exact inv_mul_cancel₀ hy0
  haveI := hloc
  obtain ⟨u, hu⟩ := isUnit_of_map_unit (Subring.inclusion hsub) _ hunitV
  let Ls := (LocalSubring.ofPrime Bs (q.comap φ)).toSubring
  have hyL : y ∈ Ls := by
    have h2 : (((u : Lsˣ) : Ls) : fractionFieldIn Cc) = y⁻¹ := congrArg Subtype.val hu
    have h3 : (((u : Lsˣ) : Ls) : fractionFieldIn Cc) * (((u⁻¹ : Lsˣ) : Ls) : fractionFieldIn Cc) = 1 := by
      rw [← Subring.coe_mul, Units.mul_inv, Subring.coe_one]
    rw [h2] at h3
    have h1 : (((u⁻¹ : Lsˣ) : Ls) : fractionFieldIn Cc) = y := by
      calc (((u⁻¹ : Lsˣ) : Ls) : fractionFieldIn Cc) = y * (y⁻¹ * (((u⁻¹ : Lsˣ) : Ls) : fractionFieldIn Cc)) := by
            rw [← mul_assoc, mul_inv_cancel₀ hy0, one_mul]
        _ = y := by rw [h3, mul_one]
    rw [← h1]; exact ((u⁻¹ : Lsˣ) : Ls).2
  obtain ⟨a, s, hs, has⟩ := exists_mul_eq_of_mem_localSubring_ofPrime Bs (q.comap φ) hyL
  apply hs
  rw [Ideal.mem_comap]
  have hse : (s : fractionFieldIn Cc) = (a : fractionFieldIn Cc) * y⁻¹ := by
    rw [has, mul_assoc, mul_inv_cancel₀ hy0, mul_one]
  have hsφ : φ s = φ a * φ ⟨y⁻¹, hyinvB⟩ := by
    apply Subtype.ext
    show ((s : fractionFieldIn Cc) : E) = ((a : fractionFieldIn Cc) : E) * ((y⁻¹ : fractionFieldIn Cc) : E)
    rw [hse]; rfl
  rw [hsφ]
  exact q.mul_mem_left _ hyinvq

end Foliation.AllRanks.Global.LocalGoodness
