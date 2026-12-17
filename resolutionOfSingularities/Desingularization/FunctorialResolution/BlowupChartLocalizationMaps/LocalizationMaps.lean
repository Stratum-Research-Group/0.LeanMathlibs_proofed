import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.NormalizedBlowupChartSubalgebra
import Desingularization.FunctorialResolution.ProofSteps.NormalizedChartOverlaps
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000

universe u

namespace Desingularization.FunctorialResolution.BlowupChartLocalizationMaps

open Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

section

variable {S R R' R'' : Type u} [CommRing S] [CommRing R] [CommRing R'] [CommRing R'']

theorem isLocalization_away_right {R' Z₁ Z : Type u} [CommRing R'] [CommRing Z₁] [CommRing Z] [Algebra R' Z₁] [Algebra R' Z]
    [Algebra Z₁ Z] [IsScalarTower R' Z₁ Z] (x y : R') [IsLocalization.Away x Z₁] [IsLocalization.Away (x * y) Z] :
    IsLocalization.Away (algebraMap R' Z₁ y) Z := by
  let e : Localization.Away (algebraMap R' Z₁ y) ≃ₐ[R'] Z :=
    IsLocalization.algEquiv (Submonoid.powers (x * y)) (Localization.Away (algebraMap R' Z₁ y)) Z
  have hext : (e : Localization.Away (algebraMap R' Z₁ y) →+* Z).comp
      (algebraMap Z₁ (Localization.Away (algebraMap R' Z₁ y))) = algebraMap Z₁ Z := by
    apply IsLocalization.ringHom_ext (Submonoid.powers x)
    ext r
    simp only [RingHom.comp_apply, RingHom.coe_coe]
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, AlgEquiv.commutes]
  let e' : Localization.Away (algebraMap R' Z₁ y) ≃ₐ[Z₁] Z :=
    { e with commutes' := fun z => by simpa using congrArg (fun φ => φ z) hext }
  exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers (algebraMap R' Z₁ y)) e'

theorem isLocalization_away_one (Z : Type u) [CommRing Z] :
    letI := (RingHom.id Z).toAlgebra; IsLocalization.Away (1 : Z) Z := by
  letI := (RingHom.id Z).toAlgebra
  exact IsLocalization.away_of_isUnit_of_bijective Z isUnit_one Function.bijective_id

theorem comap_map_isPrime_of_away {Z : Type u} [CommRing Z] (α : R →+* Z) (α' : R' →+* Z) (u : R) {𝔭 : Ideal R} (hp : 𝔭.IsPrime)
    (hu : u ∉ 𝔭) (hZ : letI := α.toAlgebra; IsLocalization.Away u Z) : (Ideal.comap α' (Ideal.map α 𝔭)).IsPrime := by
  letI := α.toAlgebra
  haveI : IsLocalization.Away u Z := hZ
  have := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers u) Z 𝔭 hp
    ((Ideal.disjoint_powers_iff_notMem_of_isPrime u).2 hu)
  exact Ideal.comap_isPrime α' _

theorem mem_comap_map_of_eq {Z : Type u} [CommRing Z] (α : R →+* Z) (α' : R' →+* Z) {𝔭 : Ideal R} {a : R} {b : R'}
    (h : α a = α' b) (ha : a ∈ 𝔭) : b ∈ Ideal.comap α' (Ideal.map α 𝔭) := by
  rw [Ideal.mem_comap, ← h]; exact Ideal.mem_map_of_mem _ ha

theorem isLocalization_away_toAlgebra {R Z : Type u} [CommRing R] [CommRing Z] [inst : Algebra R Z] (u : R)
    [h : IsLocalization.Away u Z] : letI := (algebraMap R Z).toAlgebra; IsLocalization.Away u Z := by
  have e : (algebraMap R Z).toAlgebra = inst := Algebra.algebra_ext _ _ fun _ => rfl
  show @IsLocalization.Away R _ u Z _ (algebraMap R Z).toAlgebra
  rw [e]
  exact h

end

section

variable {R₀ R₀' : Type u} [CommRing R₀] [CommRing R₀'] [Algebra R₀ R₀'] (s : R₀) [IsLocalization.Away s R₀']
  (I : Ideal R₀) (f : R₀)

noncomputable def localizationMap : Localization.Away f →+* Localization.Away (algebraMap R₀ R₀' f) :=
  IsLocalization.Away.lift f (g := (algebraMap R₀' (Localization.Away (algebraMap R₀ R₀' f))).comp (algebraMap R₀ R₀'))
    (IsLocalization.Away.algebraMap_isUnit (R := R₀') (algebraMap R₀ R₀' f))

theorem localizationMap_algebraMap (r : R₀) : localizationMap (R₀' := R₀') f (algebraMap R₀ _ r) = algebraMap R₀' _ (algebraMap R₀ R₀' r) := by
  unfold localizationMap; rw [IsLocalization.Away.lift_eq]; rfl

theorem localizationMap_inverse : localizationMap (R₀' := R₀') f (IsLocalization.Away.invSelf f) =
    IsLocalization.Away.invSelf (algebraMap R₀ R₀' f) := by
  have h1 := congrArg (localizationMap (R₀' := R₀') f) (IsLocalization.Away.mul_invSelf (S := Localization.Away f) f)
  rw [map_mul, localizationMap_algebraMap, map_one] at h1
  have h2 := IsLocalization.Away.mul_invSelf (R := R₀') (S := Localization.Away (algebraMap R₀ R₀' f)) (algebraMap R₀ R₀' f)
  have hu : IsUnit (algebraMap R₀' (Localization.Away (algebraMap R₀ R₀' f)) (algebraMap R₀ R₀' f)) :=
    IsLocalization.Away.algebraMap_isUnit _
  exact hu.mul_left_cancel (h1.trans h2.symm)

theorem localizationMap_blowupChart : ∀ x ∈ Desingularization.FunctorialResolution.FormalTubes.blowupChart I f,
    localizationMap (R₀' := R₀') f x ∈ Desingularization.FunctorialResolution.FormalTubes.blowupChart (I.map (algebraMap R₀ R₀')) (algebraMap R₀ R₀' f) := by
  intro x hx
  unfold Desingularization.FunctorialResolution.FormalTubes.blowupChart at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    rw [map_mul, localizationMap_algebraMap, localizationMap_inverse]
    exact Algebra.subset_adjoin ⟨_, Ideal.mem_map_of_mem _ hg, rfl⟩
  | algebraMap r =>
    rw [localizationMap_algebraMap]; exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

theorem localizationMap_isLocalization :
    letI := (localizationMap (R₀' := R₀') f).toAlgebra
    IsLocalization.Away (algebraMap R₀ (Localization.Away f) s) (Localization.Away (algebraMap R₀ R₀' f)) := by
  letI := (localizationMap (R₀' := R₀') f).toAlgebra
  haveI : IsScalarTower R₀ (Localization.Away f) (Localization.Away (algebraMap R₀ R₀' f)) :=
    IsScalarTower.of_algebraMap_eq fun r => by
      show _ = localizationMap (R₀' := R₀') f (algebraMap R₀ _ r)
      rw [localizationMap_algebraMap, ← IsScalarTower.algebraMap_apply]
  exact IsLocalization.Away.commutes (R := R₀) (Localization.Away f) R₀' _ f s

private theorem exists_integralClosure_away_map {B L B' L' : Type u} [CommRing B] [CommRing L] [CommRing B'] [CommRing L']
    [Algebra B L] [Algebra B B'] [Algebra L L'] [Algebra B' L'] [Algebra B L']
    [IsScalarTower B L L'] [IsScalarTower B B' L'] (sB : B)
    [IsLocalization.Away sB B'] [IsLocalization.Away (algebraMap B L sB) L'] :
    ∃ ρ : integralClosure B L →+* integralClosure B' L',
      (letI := ρ.toAlgebra
       IsLocalization.Away (algebraMap B (integralClosure B L) sB) (integralClosure B' L')) ∧
      ∀ x, (ρ x : L') = algebraMap L L' (x : L) := by
  have hint : ∀ x : integralClosure B L, IsIntegral B' (algebraMap L L' (x : L)) := fun x =>
    ((x.2 : IsIntegral B (x : L)).map (IsScalarTower.toAlgHom B L L')).tower_top
  let ρ : integralClosure B L →+* integralClosure B' L' :=
    RingHom.codRestrict ((algebraMap L L').comp (integralClosure B L).val.toRingHom) (integralClosure B' L') hint
  letI := ρ.toAlgebra
  haveI : IsScalarTower (integralClosure B L) (integralClosure B' L') L' :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower B (integralClosure B L) (integralClosure B' L') :=
    IsScalarTower.of_algebraMap_eq fun x => Subtype.ext (IsScalarTower.algebraMap_apply B L L' x)
  exact ⟨ρ, IsLocalization.Away.integralClosure (R := B) (S := L) (Rf := B') (Sf := L') sB, fun _ => rfl⟩

theorem exists_blowupChart_base_change : ∃ α : Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChartSubalgebra I f →+* Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChartSubalgebra (I.map (algebraMap R₀ R₀')) (algebraMap R₀ R₀' f),
    (letI := α.toAlgebra
     IsLocalization.Away (algebraMap R₀ (Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChartSubalgebra I f) s)
      (Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChartSubalgebra (I.map (algebraMap R₀ R₀')) (algebraMap R₀ R₀' f))) ∧
    ∀ x, ((α x : Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChartSubalgebra (I.map (algebraMap R₀ R₀')) (algebraMap R₀ R₀' f)) : Localization.Away (algebraMap R₀ R₀' f)) =
      localizationMap (R₀' := R₀') f (x : Localization.Away f) := by
  set L := Localization.Away f
  set L' := Localization.Away (algebraMap R₀ R₀' f)
  set B := Desingularization.FunctorialResolution.FormalTubes.blowupChart I f
  set B' := Desingularization.FunctorialResolution.FormalTubes.blowupChart (I.map (algebraMap R₀ R₀')) (algebraMap R₀ R₀' f)
  set φ := localizationMap (R₀' := R₀') f
  letI iLL : Algebra L L' := φ.toAlgebra
  haveI hLL : IsLocalization.Away (algebraMap R₀ L s) L' := localizationMap_isLocalization s f
  let ψ : B →+* B' := RingHom.codRestrict (φ.comp (B.val : B →+* L)) B' (fun x => localizationMap_blowupChart I f x x.2)
  letI iBB : Algebra B B' := ψ.toAlgebra
  set sB : B := algebraMap R₀ B s
  have hSφ : φ (algebraMap R₀ L s) = algebraMap R₀' L' (algebraMap R₀ R₀' s) := localizationMap_algebraMap f s
  have hBloc : IsLocalization.Away sB B' := by
    refine IsLocalization.Away.mk sB ?_ ?_ ?_
    · have : algebraMap B B' sB = algebraMap R₀' B' (algebraMap R₀ R₀' s) := Subtype.ext hSφ
      rw [this]
      exact (IsLocalization.Away.algebraMap_isUnit (S := R₀') s).map _
    · rintro ⟨z, hz⟩
      have P : ∃ (n : ℕ) (a : L) (_ : a ∈ B), z * algebraMap R₀' L' (algebraMap R₀ R₀' s) ^ n = φ a := by
        induction hz using Algebra.adjoin_induction with
        | mem x hx =>
          obtain ⟨g', hg', rfl⟩ := hx
          obtain ⟨⟨⟨g, hg⟩, ⟨_, n, rfl⟩⟩, hgg⟩ :=
            (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers s) R₀').1 hg'
          refine ⟨n, algebraMap R₀ L g * IsLocalization.Away.invSelf f,
            Algebra.subset_adjoin ⟨g, hg, rfl⟩, ?_⟩
          simp only at hgg
          rw [map_mul, localizationMap_algebraMap, localizationMap_inverse, ← hgg]
          simp only [map_mul, map_pow]
          ring
        | algebraMap r =>
          obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (S := R₀') s r
          refine ⟨n, algebraMap R₀ L a, Subalgebra.algebraMap_mem _ _, ?_⟩
          rw [localizationMap_algebraMap, ← ha, map_mul, map_pow]
        | add x y _ _ hx hy =>
          obtain ⟨n, a, ha, hxa⟩ := hx
          obtain ⟨m, b, hb, hyb⟩ := hy
          refine ⟨n + m, a * algebraMap R₀ L s ^ m + b * algebraMap R₀ L s ^ n,
            add_mem (mul_mem ha (pow_mem (Subalgebra.algebraMap_mem _ _) _))
              (mul_mem hb (pow_mem (Subalgebra.algebraMap_mem _ _) _)), ?_⟩
          rw [map_add, map_mul, map_mul, map_pow, map_pow, hSφ, ← hxa, ← hyb]
          ring
        | mul x y _ _ hx hy =>
          obtain ⟨n, a, ha, hxa⟩ := hx
          obtain ⟨m, b, hb, hyb⟩ := hy
          refine ⟨n + m, a * b, mul_mem ha hb, ?_⟩
          rw [map_mul, ← hxa, ← hyb]
          ring
      obtain ⟨n, a, ha, hza⟩ := P
      refine ⟨n, ⟨a, ha⟩, Subtype.ext ?_⟩
      show z * (φ (algebraMap R₀ L s)) ^ n = φ a
      rw [hSφ, hza]
    · rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
      have hab' : algebraMap L L' a = algebraMap L L' b := congrArg Subtype.val hab
      obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (S := L') (algebraMap R₀ L s) hab'
      exact ⟨n, Subtype.ext hn⟩
  haveI := hBloc
  haveI : IsScalarTower B L L' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower B B' L' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsLocalization.Away (algebraMap B L sB) L' := hLL
  exact (exists_integralClosure_away_map (B := B) (L := L) (B' := B') (L' := L') sB).elim fun ρ h => ⟨ρ, h.1, h.2⟩

end

section

variable {S R R' R'' : Type u} [CommRing S] [CommRing R] [CommRing R'] [CommRing R'']

theorem overlap_isLocalization_away {R₀ : Type u} [CommRing R₀] {A₁ A₂ : Type u} [CommRing A₁] [CommRing A₂] [Algebra R₀ A₁]
    [Algebra R₀ A₂] (x : A₁) (x' : A₂) (Φ : Localization.Away x ≃ₐ[R₀] Localization.Away x') :
    letI := ((Φ : Localization.Away x →+* Localization.Away x').comp (algebraMap A₁ (Localization.Away x))).toAlgebra
    IsLocalization.Away x (Localization.Away x') := by
  letI := ((Φ : Localization.Away x →+* Localization.Away x').comp (algebraMap A₁ (Localization.Away x))).toAlgebra
  let e : Localization.Away x ≃ₐ[A₁] Localization.Away x' :=
    AlgEquiv.ofRingEquiv (f := Φ.toRingEquiv) (fun r => rfl)
  exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers x) e

theorem mem_blowupChart_of_mem {R₀ : Type u} [CommRing R₀] (I : Ideal R₀) (j : R₀) {z : R₀} (hz : z ∈ I) :
    algebraMap R₀ (Localization.Away j) z * IsLocalization.Away.invSelf j ∈ Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChartSubalgebra I j := by
  have hg : algebraMap R₀ (Localization.Away j) z * IsLocalization.Away.invSelf j ∈
      Algebra.adjoin R₀ {x | ∃ g ∈ I, x = algebraMap R₀ (Localization.Away j) g * IsLocalization.Away.invSelf j} :=
    Algebra.subset_adjoin ⟨z, hz, rfl⟩
  exact isIntegral_algebraMap (R := Algebra.adjoin R₀ _) (x := ⟨_, hg⟩)

theorem exists_generator_not_mem {R₀ R₀' : Type u} [CommRing R₀] [CommRing R₀'] (φ : R₀ →+* R₀') (J : Ideal R₀) (j : R₀')
    (hj : j ∈ J.map φ) (𝔮 : Ideal (Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChartSubalgebra (J.map φ) j)) (h𝔮 : (1 : Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChartSubalgebra (J.map φ) j) ∉ 𝔮) :
    ∃ (t : R₀) (ht : t ∈ J), (⟨_, mem_blowupChart_of_mem (J.map φ) j (Ideal.mem_map_of_mem φ ht)⟩ : Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChartSubalgebra (J.map φ) j) ∉ 𝔮 := by
  by_contra hcon
  push_neg at hcon
  have hA : ∀ z ∈ J.map φ, ∃ y ∈ 𝔮,
      (y : Localization.Away j) = algebraMap R₀' _ z * IsLocalization.Away.invSelf j := by
    intro z hz
    rw [Ideal.map] at hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨t, ht, rfl⟩ := hx
      exact ⟨_, hcon t ht, rfl⟩
    | zero => exact ⟨0, 𝔮.zero_mem, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, hae⟩ := hx
      obtain ⟨b, hb, hbe⟩ := hy
      exact ⟨a + b, 𝔮.add_mem ha hb, by simp [hae, hbe, add_mul]⟩
    | smul c x _ hx =>
      obtain ⟨a, ha, hae⟩ := hx
      exact ⟨algebraMap R₀' _ c * a, 𝔮.mul_mem_left _ ha, by simp [hae, mul_assoc]⟩
  obtain ⟨y, hy, hye⟩ := hA j hj
  have : y = 1 := Subtype.ext (hye.trans (IsLocalization.Away.mul_invSelf j))
  exact h𝔮 (this ▸ hy)

theorem map_isPrime_of_away {Z : Type u} [CommRing Z] (α : R →+* Z) (u : R) {𝔭 : Ideal R} (hp : 𝔭.IsPrime)
    (hu : u ∉ 𝔭) (hZ : letI := α.toAlgebra; IsLocalization.Away u Z) : (Ideal.map α 𝔭).IsPrime := by
  have := comap_map_isPrime_of_away α (RingHom.id Z) u hp hu hZ
  rwa [Ideal.comap_id] at this

end

end Desingularization.FunctorialResolution.BlowupChartLocalizationMaps
