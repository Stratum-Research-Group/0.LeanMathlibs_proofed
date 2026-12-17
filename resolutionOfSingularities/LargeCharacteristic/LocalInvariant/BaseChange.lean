import LargeCharacteristic.LocalInvariant.Defs
import LargeCharacteristic.Invariant.Defs
import LargeCharacteristic.Taylor
import LargeCharacteristic.LocalInvariant.Independence
import LargeCharacteristic.Invariant.TayMap
import LargeCharacteristic.LocalInvariant.BaseChangeFS
import LargeCharacteristic.TaylorExistence

noncomputable section

namespace LargeCharacteristic

open IsLocalRing

namespace LocalInvariant

universe u

variable {O₁ O₂ D₁ D₂ : Type u} [CommRing O₁] [IsLocalRing O₁] [IsNoetherianRing O₁] [CommRing O₂]
  [IsLocalRing O₂] [IsNoetherianRing O₂] [CommRing D₁] [IsLocalRing D₁] [CommRing D₂]
  [IsLocalRing D₂] {p : ℕ} [Fact p.Prime] [CharP (ResidueField D₁) p] [CharP (ResidueField D₂) p]

open Classical in

theorem exists_tayMap_of_fs (hD₁ : IsClassDD D₁) (hD₂ : IsClassDD D₂) (ρ : O₁ →+* O₂)
    [IsLocalHom ρ] {ι₁ : O₁ →+* D₁} (hι₁ : IsLocalCompletion ι₁)
    {ι₂ : O₂ →+* D₂} (hι₂ : IsLocalCompletion ι₂) (hflat : (ι₂.comp ρ).Flat) {θ : D₁ →+* D₂}
    (hθ : θ.comp ι₁ = ι₂.comp ρ)
    (hS : IsRegularLocalRing (O₂ ⧸ (maximalIdeal O₁).map ρ))
    {ιB : Type*} (b : ιB → O₁) (hb : IsPBasis p (fun i => residue O₁ (b i)))
    (d : ιB → Derivation ℤ (O₂ ⧸ (maximalIdeal O₁).map ρ) (O₂ ⧸ (maximalIdeal O₁).map ρ))
    (hd : ∀ i j, d i (Ideal.Quotient.mk ((maximalIdeal O₁).map ρ) (ρ (b j))) =
      if j = i then 1 else 0) :
    ∃ (n : ℕ) (φ₁ : MvPowerSeries (Fin n) (ResidueField D₁) →+* D₁) (s : Set ιB) (e : ℕ)
      (φ₂ : MvPowerSeries (Fin n ⊕ (s ⊕ Fin e)) (ResidueField D₂) →+* D₂)
      (θ₀ : MvPowerSeries (Fin n) (ResidueField D₁) →+*
        MvPowerSeries (Fin n ⊕ (s ⊕ Fin e)) (ResidueField D₂))
      (j : ResidueField D₁ →+* ResidueField D₂),
      IsReductionProjection D₁ φ₁ ∧ IsReductionProjection D₂ φ₂ ∧ s.Finite ∧
      IsTayMap p j (fun i => residue D₁ (ι₁ (b i))) s θ₀ ∧
      φ₂.comp θ₀ = θ.comp φ₁ ∧
      ∀ (m : ℕ) (x : Fin m → D₁) (f : MonicSystem (MvPowerSeries (Fin n) (ResidueField D₁)) (Fin m)),
        Function.Surjective (MvPolynomial.eval₂Hom φ₁ x) → IsCharacteristicSystem D₁ φ₁ x f →
          Function.Surjective (MvPolynomial.eval₂Hom φ₂ (θ ∘ x)) ∧
            IsCharacteristicSystem D₂ φ₂ (θ ∘ x) (f.map θ₀) := by
  classical
  have : IsNoetherianRing D₁ := hD₁.isNoetherianRing
  have : IsNoetherianRing D₂ := hD₂.isNoetherianRing
  have : IsAdicComplete (maximalIdeal D₁) D₁ := hD₁.isAdicComplete
  have : IsAdicComplete (maximalIdeal D₂) D₂ := hD₂.isAdicComplete
  have : CharP D₁ p := baseChange_charP_of_isClassDD hD₁
  have hm₁ := baseChange_map_maximalIdeal_of_isLocalCompletion hι₁
  have hm₂ := baseChange_map_maximalIdeal_of_isLocalCompletion hι₂
  have hρm : (maximalIdeal O₁).map ρ ≤ maximalIdeal O₂ := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap]
    exact (mem_maximalIdeal _).2 fun h => (mem_maximalIdeal _).1 ha (isUnit_of_map_unit ρ a h)
  have hθm : (maximalIdeal D₁).map θ ≤ maximalIdeal D₂ := by
    rw [← hm₁, Ideal.map_map, hθ, ← Ideal.map_map, ← hm₂]
    exact Ideal.map_mono hρm
  obtain ⟨n, φ, hφ, -⟩ := ClassDD.exists_isReductionProjection hD₁
  have hb₁ := baseChange_isPBasis_residue_of_isLocalCompletion hι₁ hb
  obtain ⟨i₁, ⟨hi₁, hi₁b⟩, -⟩ :=
    coefficientField_existsUnique (p := p) hb₁ (fun i => ι₁ (b i)) (fun i => rfl)
  obtain ⟨φ₁, hφ₁, hφ₁C, -⟩ := baseChange_exists_reductionProjection_comp_C hD₁ hφ i₁ hi₁
  have hφ₁b : ∀ i, φ₁ (MvPowerSeries.C (residue D₁ (ι₁ (b i)))) = ι₁ (b i) := fun i => by
    rw [← RingHom.comp_apply, hφ₁C, hi₁b]
  obtain ⟨s, e, φ₂, θ₀, j, hs, hθ₀, hθ₀inj, hcomp, hC, hX, honto, hker, hmax⟩ :=
    exists_tayData_of_fs hD₁ hD₂ ρ hι₁ hι₂ hflat hθ hS b hb d hd hφ₁ hφ₁b
  have : Fintype s := hs.fintype
  have hflat' : (θ.comp ι₁).Flat := by rw [hθ]; exact hflat
  obtain ⟨hφ₂, htr⟩ := baseChangeCore ι₁ (maximalIdeal O₁) hm₁ θ hflat' hθm hφ₁ φ₂ θ₀ hθ₀inj hcomp
    hC hX honto hker hmax
  exact ⟨n, φ₁, s, e, φ₂, θ₀, j, hφ₁, hφ₂, hs, hθ₀, hcomp, htr⟩

theorem exists_sepMap_of_sep (hD₁ : IsClassDD D₁) (hD₂ : IsClassDD D₂) (ρ : O₁ →+* O₂)
    [IsLocalHom ρ] {ι₁ : O₁ →+* D₁} (hι₁ : IsLocalCompletion ι₁)
    {ι₂ : O₂ →+* D₂} (hι₂ : IsLocalCompletion ι₂) (hflat : (ι₂.comp ρ).Flat) {θ : D₁ →+* D₂}
    (hθ : θ.comp ι₁ = ι₂.comp ρ)
    (hS : (maximalIdeal O₁).map ρ = maximalIdeal O₂) (hj : IsPSeparable p (ResidueField.map ρ)) :
    ∃ (n : ℕ) (φ₁ : MvPowerSeries (Fin n) (ResidueField D₁) →+* D₁)
      (φ₂ : MvPowerSeries (Fin n) (ResidueField D₂) →+* D₂) (j : ResidueField D₁ →+* ResidueField D₂),
      IsReductionProjection D₁ φ₁ ∧ IsReductionProjection D₂ φ₂ ∧ IsPSeparable p j ∧
      φ₂.comp (MvPowerSeries.map j) = θ.comp φ₁ ∧
      ∀ (m : ℕ) (x : Fin m → D₁) (f : MonicSystem (MvPowerSeries (Fin n) (ResidueField D₁)) (Fin m)),
        Function.Surjective (MvPolynomial.eval₂Hom φ₁ x) → IsCharacteristicSystem D₁ φ₁ x f →
          Function.Surjective (MvPolynomial.eval₂Hom φ₂ (θ ∘ x)) ∧
            IsCharacteristicSystem D₂ φ₂ (θ ∘ x) (f.map (MvPowerSeries.map j)) := by
  classical
  have : IsNoetherianRing D₁ := hD₁.isNoetherianRing
  have : IsNoetherianRing D₂ := hD₂.isNoetherianRing
  have : IsAdicComplete (maximalIdeal D₂) D₂ := hD₂.isAdicComplete
  have : CharP D₂ p := baseChange_charP_of_isClassDD hD₂
  have hm₁ := baseChange_map_maximalIdeal_of_isLocalCompletion hι₁
  have hm₂ := baseChange_map_maximalIdeal_of_isLocalCompletion hι₂
  have hθm : (maximalIdeal D₁).map θ = maximalIdeal D₂ := by
    rw [← hm₁, Ideal.map_map, hθ, ← Ideal.map_map, hS, hm₂]
  have hθloc : IsLocalHom θ := ⟨fun a ha => by
    by_contra h
    have h' : θ a ∈ maximalIdeal D₂ := hθm ▸ Ideal.mem_map_of_mem θ ((mem_maximalIdeal a).2 h)
    exact (mem_maximalIdeal _).1 h' ha⟩
  have hι₁loc := baseChange_isLocalHom_of_isLocalCompletion hι₁
  have hι₂loc := baseChange_isLocalHom_of_isLocalCompletion hι₂
  set j : ResidueField D₁ →+* ResidueField D₂ := ResidueField.map θ with hjdef
  have hbij : ∀ {A B : Type u} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]
      {ι : A →+* B} (hι : IsLocalCompletion ι) [IsLocalHom ι],
      Function.Bijective (ResidueField.map ι) := fun {A B} _ _ _ _ {ι} hι _ =>
    ⟨(ResidueField.map ι).injective, fun c => by
      obtain ⟨a, ha⟩ := baseChange_residue_surjective_of_isLocalCompletion hι c
      exact ⟨residue A a, by rw [ResidueField.map_residue, ha]⟩⟩
  let e₁ := RingEquiv.ofBijective _ (hbij hι₁)
  let e₂ := RingEquiv.ofBijective _ (hbij hι₂)
  have he₁ : (e₁ : ResidueField O₁ →+* ResidueField D₁) = ResidueField.map ι₁ :=
    RingHom.ext fun _ => rfl
  have he₂ : (e₂ : ResidueField O₂ →+* ResidueField D₂) = ResidueField.map ι₂ :=
    RingHom.ext fun _ => rfl
  have hcommute : j.comp (ResidueField.map ι₁) = (ResidueField.map ι₂).comp (ResidueField.map ρ) := by
    ext c
    obtain ⟨a, rfl⟩ := residue_surjective c
    simp only [RingHom.comp_apply, ResidueField.map_residue, hjdef]
    rw [← RingHom.comp_apply θ ι₁, hθ, RingHom.comp_apply]
  have hsepj : IsPSeparable p j := by
    have h1 : IsPSeparable p ((e₂ : ResidueField O₂ →+* ResidueField D₂).comp (ResidueField.map ρ)) :=
      hj.comp (baseChange_isPSeparable_ringEquiv e₂)
    rw [he₂, ← hcommute] at h1
    have h2 := (baseChange_isPSeparable_ringEquiv e₁.symm).comp h1
    have h3 : (j.comp (ResidueField.map ι₁)).comp (e₁.symm : ResidueField D₁ →+* ResidueField O₁) = j := by
      ext c
      rw [RingHom.comp_apply, RingHom.comp_apply, ← he₁, RingEquiv.coe_toRingHom,
        RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]
    rwa [h3] at h2
  obtain ⟨n, φ₁, hφ₁, -⟩ := ClassDD.exists_isReductionProjection hD₁
  have hφ₁loc := hφ₁.isProjection.isLocalHom
  have hi₁ : ∀ c, residue D₁ (φ₁ (MvPowerSeries.C c)) = c := hφ₁.isProjection.residue_apply_C
  obtain ⟨B, hB⟩ := exists_isPBasis (p := p) (ResidueField D₁)
  have hjB : IsPIndependent p (fun x : B => j x) := hsepj B hB.isPIndependent
  have hjB' : IsPIndependent p (Subtype.val : (j '' B) → ResidueField D₂) :=
    IsPIndependent.comp_equiv (Equiv.Set.image j B j.injective) hjB
  obtain ⟨S, hBS, hS'⟩ := PBasis.exists_isPBasis_superset hjB'
  let lift : S → D₂ := fun y => if h : ∃ b ∈ B, j b = y.1 then θ (φ₁ (MvPowerSeries.C h.choose))
    else (residue_surjective y.1).choose
  have hlift : ∀ y, residue D₂ (lift y) = y := by
    intro y
    by_cases h : ∃ b ∈ B, j b = y.1
    · simp only [lift, dif_pos h]
      rw [← ResidueField.map_residue θ, hi₁, h.choose_spec.2]
    · simp only [lift, dif_neg h]
      exact (residue_surjective y.1).choose_spec
  obtain ⟨i₂, ⟨hi₂, hi₂S⟩, -⟩ := coefficientField_existsUnique (p := p) hS' lift hlift
  have hi₂j : i₂.comp j = θ.comp (φ₁.comp MvPowerSeries.C) := by
    apply eq_of_residue_comp_eq (p := p) hB
    · ext c
      simp only [RingHom.comp_apply, hi₂]
      rw [← ResidueField.map_residue θ, hi₁]
    · intro b
      have hmem : j b ∈ S := hBS ⟨b, b.2, rfl⟩
      have h := hi₂S ⟨j b, hmem⟩
      have hex : ∃ b' ∈ B, j b' = j b := ⟨b, b.2, rfl⟩
      simp only [lift, dif_pos hex] at h
      simp only [RingHom.comp_apply]
      rw [h]
      have : hex.choose = b := j.injective hex.choose_spec.2
      rw [this]
  have hy : ∀ k, θ (φ₁ (MvPowerSeries.X k)) ∈ maximalIdeal D₂ := fun k => by
    refine (mem_maximalIdeal _).2 fun h => ?_
    have h' := isUnit_of_map_unit φ₁ (MvPowerSeries.X k) (isUnit_of_map_unit θ (φ₁ (MvPowerSeries.X k)) h)
    rw [MvPowerSeries.isUnit_iff_constantCoeff] at h'
    simp at h'
  obtain ⟨φ₂, ⟨hφ₂C, hφ₂X, hφ₂pow⟩, -⟩ := substitution_existsUnique i₂ (maximalIdeal D₂)
    (fun k => θ (φ₁ (MvPowerSeries.X k))) hy
  have hφ₂Cc : ∀ c, φ₂ (MvPowerSeries.C c) = i₂ c := fun c => by rw [← hφ₂C, RingHom.comp_apply]
  have hmapm : (seriesMaximalIdeal (Fin n) (ResidueField D₁)).map (MvPowerSeries.map j) ≤
      seriesMaximalIdeal (Fin n) (ResidueField D₂) := by
    rw [Ideal.map_le_iff_le_comap]
    intro v hv
    rw [Ideal.mem_comap, mem_seriesMaximalIdeal, MvPowerSeries.constantCoeff_map,
      mem_seriesMaximalIdeal.1 hv, map_zero]
  have hφ₁m : (seriesMaximalIdeal (Fin n) (ResidueField D₁)).map φ₁ ≤ maximalIdeal D₁ := by
    rw [Ideal.map_le_iff_le_comap]
    intro v hv
    rw [Ideal.mem_comap]
    refine (mem_maximalIdeal _).2 fun h => ?_
    have h' := isUnit_of_map_unit φ₁ _ h
    rw [MvPowerSeries.isUnit_iff_constantCoeff, mem_seriesMaximalIdeal.1 hv] at h'
    exact not_isUnit_zero h'
  have hcomp : φ₂.comp (MvPowerSeries.map j) = θ.comp φ₁ := by
    obtain ⟨Φ, -, huniq⟩ := substitution_existsUnique (θ.comp (φ₁.comp MvPowerSeries.C))
      (maximalIdeal D₂) (fun k => θ (φ₁ (MvPowerSeries.X k))) hy
    have h1 := huniq (φ₂.comp (MvPowerSeries.map j)) ⟨by
        ext c
        rw [RingHom.comp_apply, RingHom.comp_apply, MvPowerSeries.map_C, hφ₂Cc, ← hi₂j,
          RingHom.comp_apply],
      fun k => by rw [RingHom.comp_apply, MvPowerSeries.map_X, hφ₂X],
      fun N => by
        rw [← Ideal.map_map]
        refine (Ideal.map_mono ?_).trans (hφ₂pow N)
        rw [Ideal.map_pow]
        exact Ideal.pow_right_mono hmapm N⟩
    have h2 := huniq (θ.comp φ₁) ⟨by rw [RingHom.comp_assoc], fun k => rfl, fun N => by
        rw [← Ideal.map_map]
        calc _ ≤ ((maximalIdeal D₁) ^ N).map θ := Ideal.map_mono (by
              rw [Ideal.map_pow]
              exact Ideal.pow_right_mono hφ₁m N)
          _ = maximalIdeal D₂ ^ N := by rw [Ideal.map_pow, hθm]⟩
    rw [h1, h2]
  have hinjmap : Function.Injective (MvPowerSeries.map (σ := Fin n) j) := by
    intro f g h
    ext μ
    have := congrArg (MvPowerSeries.coeff μ) h
    rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_map] at this
    exact j.injective this
  have hC : ∀ c, residue D₂ (φ₂ (MvPowerSeries.C c)) = c := fun c => by rw [hφ₂Cc, hi₂]
  have hX : ∀ k, φ₂ (MvPowerSeries.X k) ∈ maximalIdeal D₂ := fun k => by rw [hφ₂X]; exact hy k
  have hflat' : (θ.comp ι₁).Flat := by rw [hθ]; exact hflat
  have hcore := baseChangeCore ι₁ (maximalIdeal O₁) hm₁ θ hflat' hθm.le hφ₁ φ₂
    (MvPowerSeries.map j) hinjmap hcomp hC hX
    (fun y => ⟨MvPowerSeries.C (residue D₂ y), by
      rw [hθm, ← residue_eq_zero_iff, map_sub, hC, sub_self]⟩)
    (fun v hv => by
      rw [hθm, ← residue_eq_zero_iff, baseChangeCore_residue φ₂ hC hX] at hv
      have h1 : v ∈ Ideal.span (Set.range (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) (ResidueField D₂))) :=
        MonicSystem.riTay_seriesMaximalIdeal_le_span (mem_seriesMaximalIdeal.2 hv)
      convert h1 using 3
      funext k
      exact MvPowerSeries.map_X j k)
    (by rw [hθm]; exact le_sup_left)
  exact ⟨n, φ₁, φ₂, j, hφ₁, hcore.1, hsepj, hcomp, hcore.2⟩

private theorem baseChange_map_span_sup {V₁ V₂ : Type*} [CommRing V₁] [CommRing V₂] {ι : Type*}
    (θ : D₁ →+* D₂) (φ₁ : V₁ →+* D₁) (φ₂ : V₂ →+* D₂) (θ₀ : V₁ →+* V₂)
    (hcomp : φ₂.comp θ₀ = θ.comp φ₁) (x : ι → D₁) (c : ι → V₁) (I : Ideal V₁) :
    Ideal.span (Set.range fun i => (θ ∘ x) i - φ₂ (θ₀ (c i))) ⊔ (I.map θ₀).map φ₂ =
      (Ideal.span (Set.range fun i => x i - φ₁ (c i)) ⊔ I.map φ₁).map θ := by
  rw [Ideal.map_sup, Ideal.map_span, Ideal.map_map, Ideal.map_map, hcomp, ← Set.range_comp]
  congr 3
  funext i
  have h : φ₂ (θ₀ (c i)) = θ (φ₁ (c i)) := by
    rw [← RingHom.comp_apply, hcomp, RingHom.comp_apply]
  simp [h, map_sub]

theorem io_eq_of_isTayMap (hD₁ : IsClassDD D₁) (hD₂ : IsClassDD D₂) {N : ℕ} [NeZero N]
    (g : Gauge N) (hg : g.Good p) (hdim₁ : ringKrullDim D₁ < N) (hdim₂ : ringKrullDim D₂ < N)
    (θ : D₁ →+* D₂) {n : ℕ} {φ₁ : MvPowerSeries (Fin n) (ResidueField D₁) →+* D₁}
    (hφ₁ : IsReductionProjection D₁ φ₁) {ιB : Type*} {b : ιB → ResidueField D₁} {s : Set ιB}
    (hs : s.Finite) {e : ℕ} {φ₂ : MvPowerSeries (Fin n ⊕ (s ⊕ Fin e)) (ResidueField D₂) →+* D₂}
    (hφ₂ : IsReductionProjection D₂ φ₂) {j : ResidueField D₁ →+* ResidueField D₂}
    {θ₀ : MvPowerSeries (Fin n) (ResidueField D₁) →+*
      MvPowerSeries (Fin n ⊕ (s ⊕ Fin e)) (ResidueField D₂)}
    (hθ₀ : IsTayMap p j b s θ₀) (hcomp : φ₂.comp θ₀ = θ.comp φ₁)
    (htr : ∀ (m : ℕ) (x : Fin m → D₁)
      (f : MonicSystem (MvPowerSeries (Fin n) (ResidueField D₁)) (Fin m)),
      Function.Surjective (MvPolynomial.eval₂Hom φ₁ x) → IsCharacteristicSystem D₁ φ₁ x f →
        Function.Surjective (MvPolynomial.eval₂Hom φ₂ (θ ∘ x)) ∧
          IsCharacteristicSystem D₂ φ₂ (θ ∘ x) (f.map θ₀)) :
    ClassDD.io D₂ g = ClassDD.io D₁ g ∧
      (∀ a : ℝ, 0 < a → a ≤ 1 → ClassDD.dIdeal D₂ g a = (ClassDD.dIdeal D₁ g a).map θ) ∧
      ClassDD.pStar D₂ g = (ClassDD.pStar D₁ g).map θ := by
  classical
  have : Fintype s := hs.fintype
  obtain ⟨m, x, hx⟩ := exists_surjective_eval₂Hom hφ₁.isProjection
  obtain ⟨f, hf⟩ := exists_isCharacteristicSystem hφ₁.isProjection x
  obtain ⟨hx₂, hf₂⟩ := htr m x f hx hf
  have hcard₁ : Fintype.card (Fin n) ≤ N := (card_lt_of_isProjection hD₁ hφ₁.isProjection hdim₁).le
  have hcard₂ : Fintype.card (Fin n ⊕ (s ⊕ Fin e)) + 1 ≤ N :=
    card_lt_of_isProjection hD₂ hφ₂.isProjection hdim₂
  have hinv₁ := ClassDD.inv_eq_inv hD₁ g hg hdim₁ hφ₁ hx hf
  have hinv₂ := ClassDD.inv_eq_inv hD₂ g hg hdim₂ hφ₂ hx₂ hf₂
  have hinv : (f.map θ₀).inv g = f.inv g := f.inv_map_of_isTayMap g hg hcard₁ hθ₀ hcard₂
  have hmu : ClassDD.mu D₂ = ClassDD.mu D₁ := by
    rw [← ClassDD.projectionRank_eq_mu hD₂ hφ₂, ← ClassDD.projectionRank_eq_mu hD₁ hφ₁,
      ← hf.deg_eq, ← hf₂.deg_eq, MonicSystem.map_deg]
  have hne : f.inv g ≠ ⊤ := by rw [← hinv₁]; exact ClassDD.inv_ne_top hD₁ g hg hdim₁
  obtain ⟨c, C, hJ⟩ := MonicSystem.exists_isOptimal f g hg hcard₁ hne
  obtain ⟨v', -, -, hI, hJ'⟩ :=
    MonicSystem.IsOptimal.map_of_isTayMap f g hg hcard₁ hθ₀ hcard₂ hJ
  refine ⟨?_, fun a ha ha1 => ?_, ?_⟩
  · simp only [ClassDD.io, hmu, hinv₁, hinv₂, hinv]
  · rw [ClassDD.dIdeal_eq hD₂ g hg hdim₂ hφ₂ hx₂ hf₂ hJ' ha ha1,
      ClassDD.dIdeal_eq hD₁ g hg hdim₁ hφ₁ hx hf hJ ha ha1, hI]
    exact baseChange_map_span_sup θ φ₁ φ₂ θ₀ hcomp x c (C.ideal a)
  · rw [ClassDD.pStar_eq hD₂ g hg hdim₂ hφ₂ hx₂ hf₂ hJ', ClassDD.pStar_eq hD₁ g hg hdim₁ hφ₁ hx hf hJ,
      plusIdeal_eq_map C v' θ₀ hI]
    exact baseChange_map_span_sup θ φ₁ φ₂ θ₀ hcomp x c C.plusIdeal

theorem io_eq_of_isPSeparable (hD₁ : IsClassDD D₁) (hD₂ : IsClassDD D₂) {N : ℕ} [NeZero N]
    (g : Gauge N) (hg : g.Good p) (hdim₁ : ringKrullDim D₁ < N) (hdim₂ : ringKrullDim D₂ < N)
    (θ : D₁ →+* D₂) {n : ℕ} {φ₁ : MvPowerSeries (Fin n) (ResidueField D₁) →+* D₁}
    (hφ₁ : IsReductionProjection D₁ φ₁) {φ₂ : MvPowerSeries (Fin n) (ResidueField D₂) →+* D₂}
    (hφ₂ : IsReductionProjection D₂ φ₂) {j : ResidueField D₁ →+* ResidueField D₂}
    (hj : IsPSeparable p j) (hcomp : φ₂.comp (MvPowerSeries.map j) = θ.comp φ₁)
    (htr : ∀ (m : ℕ) (x : Fin m → D₁)
      (f : MonicSystem (MvPowerSeries (Fin n) (ResidueField D₁)) (Fin m)),
      Function.Surjective (MvPolynomial.eval₂Hom φ₁ x) → IsCharacteristicSystem D₁ φ₁ x f →
        Function.Surjective (MvPolynomial.eval₂Hom φ₂ (θ ∘ x)) ∧
          IsCharacteristicSystem D₂ φ₂ (θ ∘ x) (f.map (MvPowerSeries.map j))) :
    ClassDD.io D₂ g = ClassDD.io D₁ g ∧
      (∀ a : ℝ, 0 < a → a ≤ 1 → ClassDD.dIdeal D₂ g a = (ClassDD.dIdeal D₁ g a).map θ) ∧
      ClassDD.pStar D₂ g = (ClassDD.pStar D₁ g).map θ := by
  classical
  obtain ⟨m, x, hx⟩ := exists_surjective_eval₂Hom hφ₁.isProjection
  obtain ⟨f, hf⟩ := exists_isCharacteristicSystem hφ₁.isProjection x
  obtain ⟨hx₂, hf₂⟩ := htr m x f hx hf
  have hcard₁ : Fintype.card (Fin n) ≤ N := (card_lt_of_isProjection hD₁ hφ₁.isProjection hdim₁).le
  have hinv₁ := ClassDD.inv_eq_inv hD₁ g hg hdim₁ hφ₁ hx hf
  have hinv₂ := ClassDD.inv_eq_inv hD₂ g hg hdim₂ hφ₂ hx₂ hf₂
  have hinv : (f.map (MvPowerSeries.map j)).inv g = f.inv g :=
    f.inv_map_of_isPSeparable g hg hcard₁ j hj
  have hmu : ClassDD.mu D₂ = ClassDD.mu D₁ := by
    rw [← ClassDD.projectionRank_eq_mu hD₂ hφ₂, ← ClassDD.projectionRank_eq_mu hD₁ hφ₁,
      ← hf.deg_eq, ← hf₂.deg_eq, MonicSystem.map_deg]
  have hne : f.inv g ≠ ⊤ := by rw [← hinv₁]; exact ClassDD.inv_ne_top hD₁ g hg hdim₁
  obtain ⟨c, C, hJ⟩ := MonicSystem.exists_isOptimal f g hg hcard₁ hne
  obtain ⟨v', -, -, hI, hJ'⟩ :=
    MonicSystem.IsOptimal.map_of_isPSeparable f g hg hcard₁ j hj hJ
  refine ⟨?_, fun a ha ha1 => ?_, ?_⟩
  · simp only [ClassDD.io, hmu, hinv₁, hinv₂, hinv]
  · rw [ClassDD.dIdeal_eq hD₂ g hg hdim₂ hφ₂ hx₂ hf₂ hJ' ha ha1,
      ClassDD.dIdeal_eq hD₁ g hg hdim₁ hφ₁ hx hf hJ ha ha1, hI]
    exact baseChange_map_span_sup θ φ₁ φ₂ _ hcomp x c (C.ideal a)
  · rw [ClassDD.pStar_eq hD₂ g hg hdim₂ hφ₂ hx₂ hf₂ hJ', ClassDD.pStar_eq hD₁ g hg hdim₁ hφ₁ hx hf hJ,
      plusIdeal_eq_map C v' _ hI]
    exact baseChange_map_span_sup θ φ₁ φ₂ _ hcomp x c C.plusIdeal

end LocalInvariant

end LargeCharacteristic

end
