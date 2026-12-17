import LargeCharacteristic.Mixed.ValuativeLevel
import LargeCharacteristic.Mixed.LogDescent.Defs
import LargeCharacteristic.ClassDD
import LargeCharacteristic.LocalInvariant.Semicontinuity
import LargeCharacteristic.LocalInvariant.SemicontinuityFactor
import LargeCharacteristic.LocalInvariant.PrimeCompletion
import LargeCharacteristic.LocalInvariant.Admissible
import LargeCharacteristic.LocalInvariant.Multiplicity
import LargeCharacteristic.LocalInvariant.Completion
import LargeCharacteristic.LocalInvariant.LengthBounds
import LargeCharacteristic.Descent.LiftProjection
import LargeCharacteristic.Mixed.LogGerm.BasicMu

noncomputable section

universe u

open IsLocalRing

namespace LargeCharacteristic.Mixed

private theorem logConverseDD_natWeights {ι : Type*} [Fintype ι] (q : ι → ℚ)
    (hq : ∀ i, 0 ≤ q i) :
    ∃ (N : ℕ) (n : ι → ℕ), 0 < N ∧ ∀ i, (n i : ℝ) = (N : ℝ) * (q i : ℝ) := by
  classical
  refine ⟨∏ i, (q i).den, fun i => ((∏ j, (q j).den) / (q i).den) * (q i).num.toNat,
    Finset.prod_pos fun i _ => (q i).den_pos, fun i => ?_⟩
  obtain ⟨c, hc⟩ : (q i).den ∣ ∏ j, (q j).den := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hnum : (((q i).num.toNat : ℕ) : ℚ) = ((q i).num : ℚ) := by
    rw [show (((q i).num.toNat : ℕ) : ℚ) = (((q i).num.toNat : ℤ) : ℚ) by norm_cast,
      Int.toNat_of_nonneg (Rat.num_nonneg.2 (hq i))]
  have h1 : (((∏ j, (q j).den) / (q i).den : ℕ) : ℚ) = c := by
    rw [hc, Nat.mul_div_cancel_left _ (q i).den_pos]
  have key : ((((∏ j, (q j).den) / (q i).den) * (q i).num.toNat : ℕ) : ℚ) =
      ((∏ j, (q j).den : ℕ) : ℚ) * q i := by
    rw [Nat.cast_mul, h1, hnum, hc, Nat.cast_mul, ← Rat.mul_den_eq_num]
    ring
  exact_mod_cast key

private theorem logConverseDD_prod_mem {R : Type*} [CommRing R] {a : ℕ} (z : Fin a → R)
    (β : Fin a → ℕ) : ∏ j, z j ^ β j ∈ Ideal.span (Set.range z) ^ (∑ j, β j) := by
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod fun j _ =>
    Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self (f := z) j)) _

private theorem logConverseDD_equation {R : Type*} [CommRing R] [IsReduced R] [IsNoetherianRing R]
    {a : ℕ} (z : Fin a → R) (w : Fin a → ℚ) (hw : ∀ j, 0 < w j ∧ w j ≤ 1) {g : R}
    (hg : g ∈ valuativeLevel z (fun j => (w j : ℝ)) 1) :
    ∃ (M : ℕ) (c : ℕ → R), 1 ≤ M ∧ (∀ l, c l ∈ Ideal.span (Set.range z) ^ l) ∧
      g ^ M + ∑ l ∈ Finset.Icc 1 M, c l * g ^ (M - l) = 0 := by
  obtain ⟨N, n, hN, hn⟩ := logConverseDD_natWeights w fun j => (hw j).1.le
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hnN : ∀ j, n j ≤ N := fun j => by
    have h1 : (n j : ℝ) ≤ N := by
      rw [hn j]
      calc (N : ℝ) * (w j : ℝ) ≤ (N : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast (hw j).2) hNpos.le
        _ = N := mul_one _
    exact_mod_cast h1
  have hg' : g ∈ valuativeLevel z (fun j => (n j : ℝ)) N := by
    have e1 : (fun j => (n j : ℝ)) = (N : ℝ) • (fun j => (w j : ℝ)) := by
      funext j; rw [hn j, Pi.smul_apply, smul_eq_mul]
    rw [e1, valuativeLevel_smul_weights _ _ _ hNpos, div_self hNpos.ne']
    exact hg
  obtain ⟨M, c, hM, hc, heq⟩ := (valuativeLevel_iff_equation z n N g).1 hg'
  refine ⟨M, c, hM, fun l => ?_, heq⟩
  refine (show valuativeMonomialIdeal z n (l * N) ≤ Ideal.span (Set.range z) ^ l from ?_) (hc l)
  rw [valuativeMonomialIdeal, Ideal.span_le]
  rintro _ ⟨β, hβ, rfl⟩
  have hl : l ≤ ∑ j, β j := by
    have h1 : l * N ≤ (∑ j, β j) * N := by
      calc l * N ≤ ∑ j, n j * β j := hβ
        _ ≤ ∑ j, N * β j := Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (hnN j)
        _ = (∑ j, β j) * N := by rw [← Finset.mul_sum, mul_comm]
    exact Nat.le_of_mul_le_mul_right h1 hN
  exact Ideal.pow_le_pow_right hl (logConverseDD_prod_mem z β)

private theorem logConverseDD_pad {R : Type*} [CommRing R] {g : R} {M M' : ℕ} (h : M ≤ M')
    {c : ℕ → R} (heq : g ^ M + ∑ l ∈ Finset.Icc 1 M, c l * g ^ (M - l) = 0) :
    g ^ M' + ∑ l ∈ Finset.Icc 1 M', (if l ≤ M then c l else 0) * g ^ (M' - l) = 0 := by
  have h1 : ∑ l ∈ Finset.Icc 1 M', (if l ≤ M then c l else 0) * g ^ (M' - l) =
      g ^ (M' - M) * ∑ l ∈ Finset.Icc 1 M, c l * g ^ (M - l) := by
    rw [Finset.mul_sum, ← Finset.sum_subset (Finset.Icc_subset_Icc_right h)
      (f := fun l => (if l ≤ M then c l else 0) * g ^ (M' - l)) ?_]
    · refine Finset.sum_congr rfl fun l hl => ?_
      obtain ⟨-, h2⟩ := Finset.mem_Icc.1 hl
      rw [if_pos h2, ← mul_assoc, mul_comm (g ^ (M' - M)), mul_assoc, ← pow_add]
      congr 2
      omega
    · intro l hl hl'
      have hlm : ¬ l ≤ M := fun h' => hl' (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hl).1, h'⟩)
      simp only [if_neg hlm, zero_mul]
  rw [h1, show g ^ M' = g ^ (M' - M) * g ^ M by rw [← pow_add]; congr 1; omega, ← mul_add, heq,
    mul_zero]

private theorem logConverseDD_eval_sub_const {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    {m : ℕ} (z : Fin m → B) (P : MvPolynomial (Fin m) A) :
    MvPolynomial.eval₂Hom f z P - f (MvPolynomial.constantCoeff P) ∈ Ideal.span (Set.range z) := by
  classical
  have h1 : P - MvPolynomial.C (MvPolynomial.constantCoeff P) ∈
      Ideal.span (Set.range (MvPolynomial.X : Fin m → MvPolynomial (Fin m) A)) := by
    rw [← Set.image_univ, MvPolynomial.mem_ideal_span_X_image]
    intro d hd
    by_contra h
    push Not at h
    have hd0 : d = 0 := by ext i; exact h i (Set.mem_univ i)
    subst hd0
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_C,
      if_pos rfl, ← MvPolynomial.constantCoeff_eq, sub_self] at hd
    exact hd rfl
  have h2 := Ideal.mem_map_of_mem (MvPolynomial.eval₂Hom f z) h1
  rw [Ideal.map_span, ← Set.range_comp] at h2
  have h3 : ((MvPolynomial.eval₂Hom f z) ∘ MvPolynomial.X) = z := funext fun i => by simp
  rw [h3, map_sub, MvPolynomial.eval₂Hom_C] at h2
  exact h2

theorem logConverseDD_mu_eq {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsReduced R]
    (hR : IsClassDD R) (p : ℕ) [Fact p.Prime] [CharP (ResidueField R) p] {n : ℕ}
    {φ : MvPowerSeries (Fin n) (ResidueField R) →+* R} (hφ : IsProjection R φ)
    {m : ℕ} (x : Fin m → R) (hgen : Function.Surjective (MvPolynomial.eval₂Hom φ x))
    {a : ℕ} (Yv : Fin a → Fin n) (w : Fin a → ℚ) (hw : ∀ j, 0 < w j ∧ w j ≤ 1)
    (hx : ∀ i, x i ∈ valuativeLevel (fun j => φ (MvPowerSeries.X (Yv j))) (fun j => (w j : ℝ)) 1)
    (y : Ideal R) [y.IsPrime] (hyY : ∀ j, φ (MvPowerSeries.X (Yv j)) ∈ y) (hyx : ∀ i, x i ∈ y) :
    ClassDD.mu (logCompletion (Localization.AtPrime y)) = projectionRank R φ := by
  classical
  set Ry := Localization.AtPrime y with hRy
  set R₂ := logCompletion Ry with hR₂def
  have hι := LocalInvariant.isLocalCompletion_adicCompletion Ry
  set ι : Ry →+* R₂ := algebraMap Ry R₂ with hιdef
  obtain ⟨hR₂, -⟩ := LocalInvariant.semicontinuityProof_isClassDD_mu_le hR p y hι
  set π : R →+* R₂ := ι.comp (algebraMap R Ry) with hπ
  have hιmax : ∀ z : Ry, ι z ∈ maximalIdeal R₂ ↔ z ∈ maximalIdeal Ry := fun z => by
    have h := Ideal.ext_iff.mp (hι.comap_pow 1) z
    simpa only [pow_one, Ideal.mem_comap] using h
  have hπmax : ∀ r : R, π r ∈ maximalIdeal R₂ ↔ r ∈ y := fun r =>
    (hιmax _).trans (IsLocalization.AtPrime.to_map_mem_maximal_iff Ry y r)
  set q := y.comap φ with hqdef
  obtain ⟨κ, _, _, m', θ, hθ, hflat, -⟩ := LocalInvariant.primeCompletion_exists p q
  obtain ⟨β, hβθ, hβloc, hβinj, hβfin, -, -, hgenβ, -, hrank⟩ :=
    LocalInvariant.primeFactor_exists.{u, 0} hR hφ y hι hθ hflat
  have hβθ' : ∀ v, β (θ v) = π (φ v) := fun v => by
    rw [← RingHom.comp_apply, hβθ]; rfl

  have hconst : ∀ r : R, ∃ c, r - φ c ∈ Ideal.span (Set.range x) := fun r => by
    obtain ⟨P, rfl⟩ := hgen r
    refine ⟨MvPolynomial.constantCoeff P, ?_⟩
    have h1 : P - MvPolynomial.C (MvPolynomial.constantCoeff P) ∈
        Ideal.span (Set.range (MvPolynomial.X : Fin m → MvPolynomial (Fin m) _)) := by
      rw [← Set.image_univ, MvPolynomial.mem_ideal_span_X_image]
      intro d hd
      by_contra h
      push Not at h
      have hd0 : d = 0 := by ext i; exact h i (Set.mem_univ i)
      subst hd0
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sub, MvPolynomial.coeff_C,
        if_pos rfl, ← MvPolynomial.constantCoeff_eq, sub_self] at hd
      exact hd rfl
    have h2 := Ideal.mem_map_of_mem (MvPolynomial.eval₂Hom φ x) h1
    rw [Ideal.map_span, ← Set.range_comp] at h2
    have h3 : ((MvPolynomial.eval₂Hom φ x) ∘ MvPolynomial.X) = x := funext fun i => by simp
    rw [h3, map_sub, MvPolynomial.eval₂Hom_C] at h2
    exact h2

  have hxmem : ∀ y' : Ideal R, y'.IsPrime → y'.comap φ = q → ∀ i, x i ∈ y' := by
    intro y' hy' hq' i
    obtain ⟨M, c, hM, hc, heq⟩ := logConverseDD_equation _ w hw (hx i)
    have hspan : Ideal.span (Set.range fun j => φ (MvPowerSeries.X (Yv j))) ≤ y' := by
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      have : MvPowerSeries.X (Yv j) ∈ q := hyY j
      rw [← hq'] at this
      exact this
    have hxM : x i ^ M ∈ y' := by
      rw [eq_neg_of_add_eq_zero_left heq]
      refine neg_mem (Ideal.sum_mem _ fun l hl => Ideal.mul_mem_right _ _ ?_)
      have hl : 1 ≤ l := (Finset.mem_Icc.1 hl).1
      exact hspan (Ideal.pow_le_self (by omega) (hc l))
    exact hy'.mem_of_pow_mem M hxM
  have huniq : ∀ y' : Ideal R, y'.IsPrime → y'.comap φ = y.comap φ → y' = y := by
    intro y' hy' hq'
    have hxspan : ∀ I : Ideal R, I.IsPrime → I.comap φ = q → Ideal.span (Set.range x) ≤ I :=
      fun I hI hIq => by
        rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; exact hxmem I hI hIq i
    ext r
    obtain ⟨c, hc⟩ := hconst r
    have e1 : ∀ I : Ideal R, I.IsPrime → I.comap φ = q → (r ∈ I ↔ c ∈ q) := fun I hI hIq => by
      rw [← hIq, Ideal.mem_comap]
      constructor
      · intro hr
        have := sub_mem hr (hxspan I hI hIq hc)
        rwa [sub_sub_cancel] at this
      · intro hc'
        have := add_mem hc' (hxspan I hI hIq hc)
        rwa [add_sub_cancel] at this
    rw [e1 y' hy' hq', e1 y inferInstance rfl]
  have hr := hrank huniq
  have := hβloc
  set V₂ := MvPowerSeries (Fin m') κ with hV₂
  have hβmax : ∀ v : V₂, MvPowerSeries.constantCoeff v = 0 → β v ∈ maximalIdeal R₂ :=
    fun v hv => by
      refine map_nonunit β v ?_
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
        hv]
      exact not_isUnit_zero
  set x₂ : Fin m → R₂ := fun i => π (x i) with hx₂
  have hx₂max : ∀ i, x₂ i ∈ maximalIdeal R₂ := fun i => (hπmax _).2 (hyx i)
  have hgen₂ : Function.Surjective (MvPolynomial.eval₂Hom β x₂) := hgenβ x hgen
  have hres : ∀ z : R₂, ∃ c : κ, z - β (MvPowerSeries.C c) ∈ maximalIdeal R₂ := fun z => by
    obtain ⟨P, rfl⟩ := hgen₂ z
    refine ⟨MvPowerSeries.constantCoeff (MvPolynomial.constantCoeff P), ?_⟩
    have h1 := logConverseDD_eval_sub_const β x₂ P
    have hsp : Ideal.span (Set.range x₂) ≤ maximalIdeal R₂ := by
      rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; exact hx₂max i
    have h2 : β (MvPolynomial.constantCoeff P) -
        β (MvPowerSeries.C (MvPowerSeries.constantCoeff (MvPolynomial.constantCoeff P))) ∈
          maximalIdeal R₂ := by
      rw [← map_sub]
      apply hβmax
      rw [map_sub, MvPowerSeries.constantCoeff_C, sub_self]
    have h3 := add_mem (hsp h1) h2
    rwa [sub_add_sub_cancel] at h3

  let e₀ : κ →+* ResidueField R₂ := (residue R₂).comp (β.comp MvPowerSeries.C)
  have he₀ : Function.Bijective e₀ := by
    refine ⟨RingHom.injective _, fun z => ?_⟩
    obtain ⟨z, rfl⟩ := residue_surjective z
    obtain ⟨c, hc⟩ := hres z
    refine ⟨c, ?_⟩
    show residue R₂ (β (MvPowerSeries.C c)) = residue R₂ z
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, ← neg_sub]
    exact neg_mem hc
  let e : κ ≃+* ResidueField R₂ := RingEquiv.ofBijective e₀ he₀
  let ε : V₂ →+* MvPowerSeries (Fin m') (ResidueField R₂) := MvPowerSeries.map e.toRingHom
  let ε' : MvPowerSeries (Fin m') (ResidueField R₂) →+* V₂ := MvPowerSeries.map e.symm.toRingHom
  have hεε' : ∀ v, ε' (ε v) = v := fun v => by
    ext d
    show MvPowerSeries.coeff d (MvPowerSeries.map e.symm.toRingHom (MvPowerSeries.map e.toRingHom v)) = _
    rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_map]
    exact e.symm_apply_apply _
  have hε'ε : ∀ v, ε (ε' v) = v := fun v => by
    ext d
    show MvPowerSeries.coeff d (MvPowerSeries.map e.toRingHom (MvPowerSeries.map e.symm.toRingHom v)) = _
    rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_map]
    exact e.apply_symm_apply _
  let β' : MvPowerSeries (Fin m') (ResidueField R₂) →+* R₂ := β.comp ε'
  have hβ'ε : ∀ v, β' (ε v) = β v := fun v => by simp only [β', RingHom.comp_apply, hεε']
  have hβ' : IsProjection R₂ β' := by
    refine ⟨fun a b h => ?_, ⟨fun v hv => ?_⟩, fun c => ?_, ?_⟩
    · have h1 := hβinj h
      rw [← hε'ε a, ← hε'ε b]
      exact congrArg ε h1
    · have h1 : IsUnit (ε' v) := isUnit_of_map_unit β _ hv
      rw [MvPowerSeries.isUnit_iff_constantCoeff] at h1 ⊢
      have h2 : MvPowerSeries.constantCoeff (ε' v) =
          e.symm (MvPowerSeries.constantCoeff v) := by
        show MvPowerSeries.constantCoeff (MvPowerSeries.map e.symm.toRingHom v) = _
        rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_map,
          MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
        rfl
      rw [h2] at h1
      have h3 := h1.map e
      simpa using h3
    · show residue R₂ (β (ε' (MvPowerSeries.C c))) = c
      have h1 : ε' (MvPowerSeries.C c) = MvPowerSeries.C (e.symm c) := by
        show MvPowerSeries.map e.symm.toRingHom (MvPowerSeries.C c) = _
        rw [MvPowerSeries.map_C]
        rfl
      rw [h1]
      exact e.apply_symm_apply c
    · exact hβfin.comp (RingHom.Finite.of_surjective ε' fun v => ⟨ε v, hεε' v⟩)
  have hgen₂' : Function.Surjective (MvPolynomial.eval₂Hom β' x₂) := fun z => by
    obtain ⟨P, rfl⟩ := hgen₂ z
    refine ⟨MvPolynomial.map ε P, ?_⟩
    simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map]
    congr 1
    exact RingHom.ext hβ'ε
  obtain ⟨F₂, hF₂⟩ := LocalInvariant.exists_isCharacteristicSystem hβ' x₂
  let C₂ : Centre (Fin m') (ResidueField R₂) :=
    Centre.standard (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
  have hC₂ : ∀ s, C₂.w s ≤ 1 := fun _ => le_rfl
  have hC₂pow : ∀ l : ℕ, C₂.ideal 1 ^ l ≤ C₂.ideal l := by
    intro l
    induction l with
    | zero => rw [pow_zero, Nat.cast_zero, C₂.ideal_of_nonpos le_rfl]; exact le_top
    | succ l ih =>
      rw [pow_succ]
      refine (Ideal.mul_mono ih le_rfl).trans ?_
      have := C₂.ideal_mul_le (l : ℝ) 1
      rwa [show ((l : ℝ) + 1) = ((l + 1 : ℕ) : ℝ) by push_cast; ring] at this
  have hmaxC : ∀ v : MvPowerSeries (Fin m') (ResidueField R₂),
      MvPowerSeries.constantCoeff v = 0 → v ∈ C₂.ideal 1 := fun v hv => by
    have hv' : v ∈ maximalIdeal (MvPowerSeries (Fin m') (ResidueField R₂)) := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
        hv]
      exact not_isUnit_zero
    rw [lengthBounds_maximalIdeal_eq_span] at hv'
    refine (Ideal.span_le.mpr ?_) hv'
    rintro _ ⟨s, rfl⟩
    exact Centre.standard_X_mem_ideal (fun _ => (1 : ℝ)) (fun _ => zero_le_one) s
  have hYC : Ideal.span (Set.range fun j => π (φ (MvPowerSeries.X (Yv j)))) ≤
      (C₂.ideal 1).map β' := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    show π (φ (MvPowerSeries.X (Yv j))) ∈ _
    rw [← hβθ', ← hβ'ε]
    refine Ideal.mem_map_of_mem _ (hmaxC _ ?_)
    have hθX : θ (MvPowerSeries.X (Yv j)) ∈ seriesMaximalIdeal (Fin m') κ := by
      rw [← Ideal.mem_comap, hθ.1]
      exact hyY j
    rw [mem_seriesMaximalIdeal] at hθX
    show MvPowerSeries.constantCoeff (MvPowerSeries.map e.toRingHom (θ _)) = 0
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_map,
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hθX, map_zero]
  have heqs : ∀ i, ∃ (M : ℕ) (c : ℕ → R₂), 1 ≤ M ∧ (∀ l : ℕ, c l ∈ (C₂.ideal (l : ℝ)).map β') ∧
      x₂ i ^ M + ∑ l ∈ Finset.Icc 1 M, c l * x₂ i ^ (M - l) = 0 := fun i => by
    obtain ⟨M, c, hM, hc, heq⟩ := logConverseDD_equation _ w hw (hx i)
    refine ⟨M, fun l => π (c l), hM, fun l : ℕ => ?_, ?_⟩
    · have h1 := Ideal.mem_map_of_mem π (hc l)
      rw [Ideal.map_pow, Ideal.map_span, ← Set.range_comp] at h1
      have h2 : (Ideal.span (Set.range (π ∘ fun j => φ (MvPowerSeries.X (Yv j))))) ^ l ≤
          (C₂.ideal l).map β' :=
        (Ideal.pow_right_mono hYC l).trans (by rw [← Ideal.map_pow]; exact Ideal.map_mono (hC₂pow l))
      exact h2 h1
    · have := congrArg π heq
      simpa [x₂, map_add, map_sum, map_mul, map_pow] using this
  choose M c hM hc heq using heqs
  have hadm := Descent.liftProjection_admissible_of_monic hβ' x₂ hF₂ C₂ hC₂ (∑ i, M i)
    (fun i => ⟨fun l => if l ≤ M i then c i l else 0, fun l _ _ => by
      show (if l ≤ M i then c i l else 0) ∈ _
      split_ifs
      · exact hc i l
      · exact zero_mem _,
      logConverseDD_pad (Finset.single_le_sum (fun j _ => Nat.zero_le (M j)) (Finset.mem_univ i))
        (heq i)⟩)
  have hred := LocalInvariant.isReductionProjection_of_admissible hR₂ hβ' hgen₂' hF₂ hadm
  have hμ := ClassDD.projectionRank_eq_mu hR₂ hred
  rw [← hμ, ← hr]
  unfold projectionRank
  let _ := β.toModule
  let _ := β'.toModule
  exact (logBasicMu_genericRank_congr ε ⟨fun a b h => by rw [← hεε' a, ← hεε' b, h],
    fun v => ⟨ε' v, hε'ε v⟩⟩ (AddEquiv.refl R₂) fun a m => by
      show β a * m = β' (ε a) * m
      rw [hβ'ε]).symm

end LargeCharacteristic.Mixed

end
