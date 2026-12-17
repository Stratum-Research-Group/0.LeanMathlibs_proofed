import LargeCharacteristic.LocalInvariant.AdmissibleTangent
import LargeCharacteristic.Foundations.Cohen

noncomputable section

namespace LargeCharacteristic

open IsLocalRing

namespace LocalInvariant

section AdmissibleParametersExists

variable {D : Type*} [CommRing D] [IsLocalRing D]

private def admissibleParametersExists_L {τ k : Type*} [Fintype τ] [Field k] :
    (τ → k) →+ MvPowerSeries τ k where
  toFun c := ∑ j, MvPowerSeries.C (c j) * MvPowerSeries.X j
  map_zero' := by simp
  map_add' c c' := by simp [Finset.sum_add_distrib, add_mul]

private theorem admissibleParametersExists_L_apply {τ k : Type*} [Fintype τ] [Field k]
    (c : τ → k) :
    admissibleParametersExists_L c = ∑ j, MvPowerSeries.C (c j) * MvPowerSeries.X j :=
  rfl

private theorem admissibleParametersExists_L_smul {τ k : Type*} [Fintype τ] [Field k] (r : k)
    (c : τ → k) :
    admissibleParametersExists_L (r • c) =
      MvPowerSeries.C r * admissibleParametersExists_L c := by
  simp only [admissibleParametersExists_L_apply, Finset.mul_sum, Pi.smul_apply, smul_eq_mul,
    map_mul, mul_assoc]

private theorem admissibleParametersExists_L_mem {τ k : Type*} [Fintype τ] [Field k]
    (c : τ → k) : admissibleParametersExists_L c ∈ maximalIdeal (MvPowerSeries τ k) := by
  rw [← seriesMaximalIdeal_eq, admissibleParametersExists_L_apply]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (X_mem_seriesMaximalIdeal j)

private theorem admissibleParametersExists_L_single {τ k : Type*} [Fintype τ] [Field k]
    [DecidableEq τ] (j : τ) :
    admissibleParametersExists_L (Pi.single j (1 : k)) = MvPowerSeries.X j := by
  rw [admissibleParametersExists_L_apply,
    Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
  simp

private theorem admissibleParametersExists_linearPart_L {τ k : Type*} [Fintype τ] [Field k]
    (c : τ → k) : linearPart (admissibleParametersExists_L c) = c := by
  classical
  funext t
  simp [admissibleParametersExists_L_apply, linearPart, MvPowerSeries.coeff_X,
    Finsupp.single_left_inj one_ne_zero]

private theorem admissibleParametersExists_linearPart_sub {τ k : Type*} [Field k]
    (f g : MvPowerSeries τ k) : linearPart (f - g) = linearPart f - linearPart g := by
  funext t
  simp [linearPart]

private theorem admissibleParametersExists_linearPart_sq {τ k : Type*} [Fintype τ] [Field k]
    {g : MvPowerSeries τ k} (hg : g ∈ maximalIdeal (MvPowerSeries τ k) ^ 2) :
    linearPart g = 0 := by
  rw [← seriesMaximalIdeal_eq, ← le_seriesOrder_iff_mem_pow] at hg
  funext t
  show MvPowerSeries.coeff (Finsupp.single t 1) g = 0
  exact MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (by simp) hg)

private theorem admissibleParametersExists_lin {τ : Type*} [Fintype τ]
    (ψ : MvPowerSeries τ (ResidueField D) →+* D)
    (hC : ∀ c, residue D (ψ (MvPowerSeries.C c)) = c)
    (hX : ∀ j, ψ (MvPowerSeries.X j) ∈ maximalIdeal D) {y : D}
    (hy : y ∈ Ideal.span (Set.range fun j => ψ (MvPowerSeries.X j))) :
    ∃ c : τ → ResidueField D, y - ψ (admissibleParametersExists_L c) ∈ maximalIdeal D ^ 2 := by
  classical
  have hL : ∀ c : τ → ResidueField D, ψ (admissibleParametersExists_L c) ∈ maximalIdeal D := by
    intro c
    rw [admissibleParametersExists_L_apply, map_sum]
    exact Ideal.sum_mem _ fun j _ => by rw [map_mul]; exact Ideal.mul_mem_left _ _ (hX j)
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact ⟨Pi.single j 1, by rw [admissibleParametersExists_L_single, sub_self]; exact Ideal.zero_mem _⟩
  | zero => exact ⟨0, by simp⟩
  | add x z _ _ hx hz =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨c', hc'⟩ := hz
    refine ⟨c + c', ?_⟩
    have e : x + z - ψ (admissibleParametersExists_L (c + c')) =
        (x - ψ (admissibleParametersExists_L c)) + (z - ψ (admissibleParametersExists_L c')) := by
      rw [map_add, map_add]; ring
    rw [e]
    exact Ideal.add_mem _ hc hc'
  | smul a x _ hx =>
    obtain ⟨c, hc⟩ := hx
    refine ⟨residue D a • c, ?_⟩
    have ha : a - ψ (MvPowerSeries.C (residue D a)) ∈ maximalIdeal D := by
      rw [← residue_eq_zero_iff, map_sub, hC, sub_self]
    have e : a • x - ψ (admissibleParametersExists_L (residue D a • c)) =
        a * (x - ψ (admissibleParametersExists_L c)) +
          (a - ψ (MvPowerSeries.C (residue D a))) * ψ (admissibleParametersExists_L c) := by
      rw [admissibleParametersExists_L_smul, map_mul, smul_eq_mul]; ring
    rw [e]
    refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ hc) ?_
    rw [pow_two]
    exact Ideal.mul_mem_mul ha (hL c)

private def admissibleParametersExists_lift {W : Type*} [CommRing W] (ψ : W →+* D) (J : Ideal D)
    (hs : ∀ y, ∃ v, y - ψ v ∈ J) (I : Ideal W) : Ideal D where
  carrier := {z | ∃ e ∈ I, z - ψ e ∈ J}
  add_mem' := by
    rintro z z' ⟨e, he, hz⟩ ⟨e', he', hz'⟩
    refine ⟨e + e', I.add_mem he he', ?_⟩
    have h : z + z' - ψ (e + e') = (z - ψ e) + (z' - ψ e') := by rw [map_add]; ring
    rw [h]
    exact J.add_mem hz hz'
  zero_mem' := ⟨0, I.zero_mem, by simp⟩
  smul_mem' := by
    rintro a z ⟨e, he, hz⟩
    obtain ⟨v, hv⟩ := hs a
    refine ⟨v * e, I.mul_mem_left v he, ?_⟩
    have h : a • z - ψ (v * e) = a * (z - ψ e) + (a - ψ v) * ψ e := by
      rw [map_mul, smul_eq_mul]; ring
    rw [h]
    exact J.add_mem (J.mul_mem_left a hz) (J.mul_mem_right _ hv)

private theorem admissibleParametersExists_sq {W : Type*} [CommRing W] [IsLocalRing W]
    (ψ : W →+* D) (J : Ideal D) (hs : ∀ y, ∃ v, y - ψ v ∈ J)
    (hm : maximalIdeal D ≤ (maximalIdeal W).map ψ ⊔ J) {y : D}
    (hy : y ∈ J ⊔ maximalIdeal D ^ 2) :
    ∃ e ∈ maximalIdeal W ^ 2, y - ψ e ∈ J := by
  have hJ : J ≤ admissibleParametersExists_lift ψ J hs (maximalIdeal W ^ 2) :=
    fun z hz => ⟨0, Ideal.zero_mem _, by simpa using hz⟩
  have hmap : (maximalIdeal W ^ 2).map ψ ≤
      admissibleParametersExists_lift ψ J hs (maximalIdeal W ^ 2) :=
    Ideal.map_le_iff_le_comap.2 fun e he => ⟨e, he, by simp⟩
  have hle : J ⊔ maximalIdeal D ^ 2 ≤
      admissibleParametersExists_lift ψ J hs (maximalIdeal W ^ 2) := by
    refine sup_le hJ ?_
    calc maximalIdeal D ^ 2 ≤ ((maximalIdeal W).map ψ ⊔ J) * ((maximalIdeal W).map ψ ⊔ J) := by
          rw [pow_two]; exact Ideal.mul_mono hm hm
      _ ≤ (maximalIdeal W ^ 2).map ψ ⊔ J := by
          rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup, pow_two, Ideal.map_mul]
          have h1 : (maximalIdeal W).map ψ * J ≤ J := Ideal.mul_le_right
          have h2 : J * (maximalIdeal W).map ψ ≤ J := Ideal.mul_le_left
          have h3 : J * J ≤ J := Ideal.mul_le_left
          exact sup_le (sup_le le_sup_left (h1.trans le_sup_right))
            (sup_le (h2.trans le_sup_right) (h3.trans le_sup_right))
      _ ≤ _ := sup_le hmap hJ
  exact hle hy

theorem admissibleParametersExists_of_span (hD : IsClassDD D) (F : WeightedProjection D)
    {σ : Type*} [Fintype σ] {φ : MvPowerSeries σ (ResidueField D) →+* D}
    (hφ : IsReductionProjection D φ) (hcard : Fintype.card σ = F.n)
    (hspan : maximalIdeal D ≤
      Ideal.span (Set.range fun k => φ (MvPowerSeries.X k)) ⊔ F.ideal 1 ⊔ maximalIdeal D ^ 2) :
    ∃ (e : Fin F.n ≃ σ) (Y : σ → MvPowerSeries σ (ResidueField D)), IsParameters Y ∧
      (∀ s, F.w s = 1 → φ (Y (e s)) ∈ F.ideal 1) ∧
      (∀ s, F.w s ≠ 1 → φ (Y (e s)) - F.φ (MvPowerSeries.X s) ∈ F.ideal 1) := by
  classical
  have := hD.isNoetherianRing
  have hφp := hφ.isProjection
  have := hφp.isLocalHom
  have := F.isProjection.isLocalHom

  have hlocφ : ∀ v ∈ maximalIdeal (MvPowerSeries σ (ResidueField D)), φ v ∈ maximalIdeal D := by
    intro v hv
    rw [mem_maximalIdeal, mem_nonunits_iff] at hv ⊢
    exact fun h => hv (isUnit_of_map_unit φ v h)
  have hlocF : ∀ v ∈ maximalIdeal (MvPowerSeries (Fin F.n) (ResidueField D)),
      F.φ v ∈ maximalIdeal D := by
    intro v hv
    rw [mem_maximalIdeal, mem_nonunits_iff] at hv ⊢
    exact fun h => hv (isUnit_of_map_unit F.φ v h)
  have hXσ : ∀ k, φ (MvPowerSeries.X k) ∈ maximalIdeal D := fun k =>
    hlocφ _ (by rw [← seriesMaximalIdeal_eq]; exact X_mem_seriesMaximalIdeal k)
  have hXF : ∀ s, F.φ (MvPowerSeries.X s) ∈ maximalIdeal D := fun s =>
    hlocF _ (by rw [← seriesMaximalIdeal_eq]; exact X_mem_seriesMaximalIdeal s)

  have hρ : 0 < projectionRank D F.φ := F.isCharacteristicSystem.deg_eq ▸ F.system.deg_pos
  have hroot : F.ideal 1 = rootIdeal F.isProjection F.centre 1 := by
    have h := rootIdeal_eq_sup (C := F.centre) F.isProjection F.surjective_eval
      F.isCharacteristicSystem F.admissible le_rfl
    simp only [Pi.zero_apply, map_zero, sub_zero] at h
    rw [h]
    rfl
  have hcomap : ∀ v, F.φ v ∈ F.ideal 1 ↔ v ∈ F.centre.ideal 1 := fun v => by
    rw [hroot]
    exact rootIdeal_map_mem_iff F.isProjection hρ F.centre v 1
  have hone : (1 : MvPowerSeries (Fin F.n) (ResidueField D)) ∉ F.centre.ideal 1 := by
    intro h
    have h1 := (F.centre.mem_ideal_iff (φ := AlgEquiv.refl) (fun _ => rfl) 1 1).1 h 0 (by simp)
    rw [exponentWeight_zero] at h1
    norm_num at h1
  have hd1m : F.ideal 1 ≤ maximalIdeal D := by
    refine le_maximalIdeal fun h => hone ?_
    have : F.φ 1 ∈ F.ideal 1 := by rw [h]; exact Submodule.mem_top
    exact (hcomap 1).1 this
  have hw1 : ∀ s, F.w s ≤ 1 := F.admissible.1
  have hzd : ∀ s, F.w s = 1 → F.φ (MvPowerSeries.X s) ∈ F.ideal 1 := by
    intro s hs
    have h := Centre.standard_X_mem_ideal (k := ResidueField D) F.w F.w_nonneg s
    rw [hs] at h
    exact Ideal.mem_sup_right (Ideal.mem_map_of_mem F.φ h)
  have hcoef : ∀ v ∈ F.centre.ideal 1, ∀ s, F.w s ≠ 1 → linearPart v s = 0 := by
    intro v hv s hs
    by_contra hne
    have h1 := (F.centre.mem_ideal_iff (φ := AlgEquiv.refl) (fun _ => rfl) 1 v).1 hv
      (Finsupp.single s 1) hne
    rw [exponentWeight_single] at h1
    exact hs (le_antisymm (hw1 s) h1)

  have hFsurj : ∀ y, ∃ v, y - F.φ v ∈ F.ideal 1 := by
    intro y
    obtain ⟨v, hv⟩ := rootIdeal_exists_sub_mem F.surjective_eval 0 y
    refine ⟨v, Ideal.mem_sup_left ?_⟩
    simpa using hv
  have hFm : maximalIdeal D ≤
      (maximalIdeal (MvPowerSeries (Fin F.n) (ResidueField D))).map F.φ ⊔ F.ideal 1 := by
    intro y hy
    obtain ⟨v, hv⟩ := hFsurj y
    have hvm : v ∈ maximalIdeal (MvPowerSeries (Fin F.n) (ResidueField D)) := by
      rw [mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      have h1 : F.φ v ∈ maximalIdeal D := by
        have h2 := Ideal.sub_mem _ hy (hd1m hv)
        rwa [sub_sub_cancel] at h2
      exact (mem_nonunits_iff.1 ((mem_maximalIdeal _).1 h1)) (hu.map F.φ)
    convert Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem F.φ hvm))
      (Ideal.mem_sup_right hv) using 1
    ring

  have hN1 : maximalIdeal D ≤
      Ideal.span (Set.range fun k => φ (MvPowerSeries.X k)) ⊔ F.ideal 1 := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal D)
      (IsNoetherian.noetherian _) ?_ ?_
    · rw [jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    · rw [Ideal.smul_eq_mul, ← pow_two]
      exact hspan
  have hφm : maximalIdeal D ≤
      (maximalIdeal (MvPowerSeries σ (ResidueField D))).map φ ⊔ F.ideal 1 := by
    refine hN1.trans (sup_le_sup_right ?_ _)
    rw [Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    exact Ideal.mem_map_of_mem φ (by rw [← seriesMaximalIdeal_eq]; exact X_mem_seriesMaximalIdeal k)

  have hφsurj : ∀ y, ∃ v, y - φ v ∈ F.ideal 1 := by
    let := φ.toAlgebra
    have : Module.Finite (MvPowerSeries σ (ResidueField D)) D := hφp.finite
    let N : Submodule (MvPowerSeries σ (ResidueField D)) D :=
      LinearMap.range (Algebra.linearMap (MvPowerSeries σ (ResidueField D)) D) ⊔
        (F.ideal 1).restrictScalars (MvPowerSeries σ (ResidueField D))
    have htop : (⊤ : Submodule (MvPowerSeries σ (ResidueField D)) D) ≤ N := by
      refine Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
        (by rw [jacobson_eq_maximalIdeal ⊥ bot_ne_top]) ?_
      intro y _
      rw [Ideal.smul_top_eq_map]
      have h1 : y - φ (MvPowerSeries.C (residue D y)) ∈ maximalIdeal D := by
        rw [← residue_eq_zero_iff, map_sub, hφp.residue_apply_C, sub_self]
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (hφm h1)
      have hy : y = (φ (MvPowerSeries.C (residue D y)) + b) + a := by
        linear_combination -hab
      rw [hy]
      exact Submodule.add_mem_sup
        (Submodule.add_mem_sup (LinearMap.mem_range.2 ⟨MvPowerSeries.C (residue D y), rfl⟩) hb) ha
    intro y
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (htop (Submodule.mem_top (x := y)))
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.1 ha
    refine ⟨v, ?_⟩
    have e : (Algebra.linearMap (MvPowerSeries σ (ResidueField D)) D) v = φ v := rfl
    rw [← hab, e]
    simpa using hb

  have hsqφ : ∀ y ∈ F.ideal 1 ⊔ maximalIdeal D ^ 2, ∃ e ∈ maximalIdeal (MvPowerSeries σ (ResidueField D)) ^ 2,
      y - φ e ∈ F.ideal 1 := fun y hy =>
    admissibleParametersExists_sq φ (F.ideal 1) hφsurj hφm hy
  have hsqF : ∀ y ∈ F.ideal 1 ⊔ maximalIdeal D ^ 2,
      ∃ e ∈ maximalIdeal (MvPowerSeries (Fin F.n) (ResidueField D)) ^ 2, y - F.φ e ∈ F.ideal 1 :=
    fun y hy => admissibleParametersExists_sq F.φ (F.ideal 1) hFsurj hFm hy

  have hlinφ : ∀ y ∈ maximalIdeal D, ∃ c : σ → ResidueField D,
      y - φ (admissibleParametersExists_L c) ∈ F.ideal 1 ⊔ maximalIdeal D ^ 2 := by
    intro y hy
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (hN1 hy)
    obtain ⟨c, hc⟩ := admissibleParametersExists_lin φ hφp.residue_apply_C hXσ ha
    refine ⟨c, ?_⟩
    have e : y - φ (admissibleParametersExists_L c) =
        b + (a - φ (admissibleParametersExists_L c)) := by
      rw [← hab]; ring
    rw [e]
    exact Ideal.add_mem _ (Ideal.mem_sup_left hb) (Ideal.mem_sup_right hc)
  have hmapF : (maximalIdeal (MvPowerSeries (Fin F.n) (ResidueField D))).map F.φ =
      Ideal.span (Set.range fun j => F.φ (MvPowerSeries.X j)) := by
    rw [mvPowerSeries_maximalIdeal_eq, Ideal.map_span, ← Set.range_comp]
    rfl
  have hlinF : ∀ y ∈ maximalIdeal D, ∃ b : Fin F.n → ResidueField D,
      y - F.φ (admissibleParametersExists_L b) ∈ F.ideal 1 ⊔ maximalIdeal D ^ 2 := by
    intro y hy
    have h1 := hFm hy
    rw [hmapF] at h1
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 h1
    obtain ⟨c, hc⟩ := admissibleParametersExists_lin F.φ F.isProjection.residue_apply_C hXF ha
    refine ⟨c, ?_⟩
    have e : y - F.φ (admissibleParametersExists_L c) =
        b + (a - F.φ (admissibleParametersExists_L c)) := by
      rw [← hab]; ring
    rw [e]
    exact Ideal.add_mem _ (Ideal.mem_sup_left hb) (Ideal.mem_sup_right hc)

  have hind : ∀ b : Fin F.n → ResidueField D,
      F.φ (admissibleParametersExists_L b) ∈ F.ideal 1 ⊔ maximalIdeal D ^ 2 →
        ∀ s, F.w s ≠ 1 → b s = 0 := by
    intro b hb s hs
    obtain ⟨e, he, hde⟩ := hsqF _ hb
    rw [← map_sub, hcomap] at hde
    have h1 := hcoef _ hde s hs
    rw [admissibleParametersExists_linearPart_sub, admissibleParametersExists_linearPart_L,
      admissibleParametersExists_linearPart_sq he] at h1
    simpa using h1

  choose α hα using fun s : {s : Fin F.n // ¬ F.w s = 1} => hlinφ _ (hXF s.1)

  let U : Submodule (ResidueField D) (σ → ResidueField D) :=
    { carrier := {c | φ (admissibleParametersExists_L c) ∈ F.ideal 1 ⊔ maximalIdeal D ^ 2}
      add_mem' := fun {c c'} hc hc' => by
        simp only [Set.mem_ofPred_eq, map_add] at hc hc' ⊢
        exact Ideal.add_mem _ hc hc'
      zero_mem' := by simp
      smul_mem' := fun r c hc => by
        simp only [Set.mem_ofPred_eq, admissibleParametersExists_L_smul, map_mul] at hc ⊢
        exact Ideal.mul_mem_left _ _ hc }
  have hK1 : ∀ b : {s : Fin F.n // ¬ F.w s = 1} → ResidueField D,
      φ (admissibleParametersExists_L (∑ s, b s • α s)) -
          ∑ s, F.φ (MvPowerSeries.C (b s)) * F.φ (MvPowerSeries.X s.1) ∈
        F.ideal 1 ⊔ maximalIdeal D ^ 2 := by
    intro b
    rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun s _ => ?_
    rw [admissibleParametersExists_L_smul, map_mul]
    have hc : φ (MvPowerSeries.C (b s)) - F.φ (MvPowerSeries.C (b s)) ∈ maximalIdeal D := by
      rw [← residue_eq_zero_iff, map_sub, hφp.residue_apply_C, F.isProjection.residue_apply_C,
        sub_self]
    have e : φ (MvPowerSeries.C (b s)) * φ (admissibleParametersExists_L (α s)) -
        F.φ (MvPowerSeries.C (b s)) * F.φ (MvPowerSeries.X s.1) =
        -(φ (MvPowerSeries.C (b s)) *
            (F.φ (MvPowerSeries.X s.1) - φ (admissibleParametersExists_L (α s)))) +
          (φ (MvPowerSeries.C (b s)) - F.φ (MvPowerSeries.C (b s))) * F.φ (MvPowerSeries.X s.1) := by
      ring
    rw [e]
    refine Ideal.add_mem _ ((Ideal.neg_mem_iff _).2 (Ideal.mul_mem_left _ _ (hα s)))
      (Ideal.mem_sup_right ?_)
    rw [pow_two]
    exact Ideal.mul_mem_mul hc (hXF s.1)
  have hαind : ∀ b : {s : Fin F.n // ¬ F.w s = 1} → ResidueField D,
      (∑ s, b s • α s) ∈ U → b = 0 := by
    intro b hb
    let b' : Fin F.n → ResidueField D := fun s => if h : F.w s = 1 then 0 else b ⟨s, h⟩
    have hsum : F.φ (admissibleParametersExists_L b') =
        ∑ s, F.φ (MvPowerSeries.C (b s)) * F.φ (MvPowerSeries.X s.1) := by
      rw [admissibleParametersExists_L_apply, map_sum,
        ← Fintype.sum_subtype_add_sum_subtype (fun s => F.w s = 1)]
      have hT : ∑ t : {s : Fin F.n // F.w s = 1},
          F.φ (MvPowerSeries.C (b' t) * MvPowerSeries.X t.1) = 0 :=
        Finset.sum_eq_zero fun t _ => by simp [b', t.2]
      rw [hT, zero_add]
      exact Finset.sum_congr rfl fun s _ => by simp [b', s.2]
    have h1 : F.φ (admissibleParametersExists_L b') ∈ F.ideal 1 ⊔ maximalIdeal D ^ 2 := by
      rw [hsum]
      have h2 := Ideal.sub_mem _ hb (hK1 b)
      rwa [sub_sub_cancel] at h2
    funext s
    have h3 := hind b' h1 s.1 s.2
    simpa [b', s.2] using h3
  have hspan' : ∀ c : σ → ResidueField D, ∃ b : {s : Fin F.n // ¬ F.w s = 1} → ResidueField D,
      c - ∑ s, b s • α s ∈ U := by
    intro c
    obtain ⟨b', hb'⟩ := hlinF _ (hlocφ _ (admissibleParametersExists_L_mem c))
    refine ⟨fun s => b' s.1, ?_⟩
    show φ (admissibleParametersExists_L (c - ∑ s : {s : Fin F.n // ¬ F.w s = 1}, b' s.1 • α s)) ∈ F.ideal 1 ⊔ maximalIdeal D ^ 2
    have hsplit : F.φ (admissibleParametersExists_L b') =
        ∑ t : {s : Fin F.n // F.w s = 1}, F.φ (MvPowerSeries.C (b' t) * MvPowerSeries.X t.1) +
          ∑ s : {s : Fin F.n // ¬ F.w s = 1},
            F.φ (MvPowerSeries.C (b' s)) * F.φ (MvPowerSeries.X s.1) := by
      rw [admissibleParametersExists_L_apply, map_sum,
        ← Fintype.sum_subtype_add_sum_subtype (fun s => F.w s = 1)]
      simp only [map_mul]
    have hT : ∑ t : {s : Fin F.n // F.w s = 1},
        F.φ (MvPowerSeries.C (b' t) * MvPowerSeries.X t.1) ∈ F.ideal 1 :=
      Ideal.sum_mem _ fun t _ => by rw [map_mul]; exact Ideal.mul_mem_left _ _ (hzd t.1 t.2)
    have e : φ (admissibleParametersExists_L (c - ∑ s : {s : Fin F.n // ¬ F.w s = 1}, b' s.1 • α s)) =
        (φ (admissibleParametersExists_L c) - F.φ (admissibleParametersExists_L b')) +
          ∑ t : {s : Fin F.n // F.w s = 1}, F.φ (MvPowerSeries.C (b' t) * MvPowerSeries.X t.1) -
          (φ (admissibleParametersExists_L (∑ s : {s : Fin F.n // ¬ F.w s = 1}, b' s.1 • α s)) -
            ∑ s : {s : Fin F.n // ¬ F.w s = 1},
              F.φ (MvPowerSeries.C (b' s)) * F.φ (MvPowerSeries.X s.1)) := by
      rw [hsplit, map_sub, map_sub]
      ring
    rw [e]
    exact Ideal.sub_mem _ (Ideal.add_mem _ hb' (Ideal.mem_sup_left hT)) (hK1 fun s => b' s.1)

  have hαli : LinearIndependent (ResidueField D) α := by
    rw [Fintype.linearIndependent_iff]
    intro b hb s
    have h := hαind b (by rw [hb]; exact U.zero_mem)
    exact congrFun h s
  have hdisj : Disjoint (Submodule.span (ResidueField D) (Set.range α)) U := by
    rw [Submodule.disjoint_def]
    intro v hv hvU
    obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (ResidueField D)).1 hv
    rw [hαind b hvU]
    simp
  have hsup : Submodule.span (ResidueField D) (Set.range α) ⊔ U = ⊤ := by
    rw [eq_top_iff]
    intro c _
    obtain ⟨b, hb⟩ := hspan' c
    have hmem : (∑ s, b s • α s) ∈ Submodule.span (ResidueField D) (Set.range α) :=
      Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ (b s) (Submodule.subset_span ⟨s, rfl⟩)
    have h := Submodule.add_mem_sup hmem hb
    simpa using h
  have hTS : Fintype.card {s : Fin F.n // F.w s = 1} + Fintype.card {s : Fin F.n // ¬ F.w s = 1} =
      Fintype.card σ := by
    have h := Fintype.card_congr (Equiv.sumCompl fun s : Fin F.n => F.w s = 1)
    rw [Fintype.card_sum, Fintype.card_fin] at h
    omega
  have hrank : Module.finrank (ResidueField D) U = Fintype.card {s : Fin F.n // F.w s = 1} := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span (ResidueField D) (Set.range α)) U
    rw [hsup, hdisj.eq_bot, finrank_bot, finrank_top, Module.finrank_fintype_fun_eq_card,
      finrank_span_eq_card hαli, add_zero] at h1
    omega
  let bU : Module.Basis {s : Fin F.n // F.w s = 1} (ResidueField D) U :=
    (Module.finBasisOfFinrankEq (ResidueField D) U hrank).reindex (Fintype.equivFin _).symm
  let β : {s : Fin F.n // F.w s = 1} → σ → ResidueField D := fun t => (bU t : σ → ResidueField D)
  have hβU : ∀ t, β t ∈ U := fun t => (bU t).2
  have hβli : LinearIndependent (ResidueField D) β :=
    bU.linearIndependent.map' U.subtype U.ker_subtype
  have hdisj2 : Disjoint (Submodule.span (ResidueField D) (Set.range β))
      (Submodule.span (ResidueField D) (Set.range α)) :=
    hdisj.symm.mono_left (Submodule.span_le.2 (Set.range_subset_iff.2 hβU))
  let γ : Fin F.n → σ → ResidueField D :=
    Sum.elim β α ∘ (Equiv.sumCompl fun s : Fin F.n => F.w s = 1).symm
  have hγli : LinearIndependent (ResidueField D) γ :=
    (hβli.sum_type hαli hdisj2).comp _ (Equiv.injective _)

  have htarget : ∀ s : Fin F.n, φ (admissibleParametersExists_L (γ s)) -
      (if F.w s = 1 then 0 else F.φ (MvPowerSeries.X s)) ∈ F.ideal 1 ⊔ maximalIdeal D ^ 2 := by
    intro s
    by_cases h : F.w s = 1
    · have hγs : γ s = β ⟨s, h⟩ := by
        show Sum.elim β α ((Equiv.sumCompl fun s : Fin F.n => F.w s = 1).symm s) = _
        rw [Equiv.sumCompl_symm_apply_of_pos (p := fun s : Fin F.n => F.w s = 1) h]
        rfl
      rw [if_pos h, sub_zero, hγs]
      exact hβU _
    · have hγs : γ s = α ⟨s, h⟩ := by
        show Sum.elim β α ((Equiv.sumCompl fun s : Fin F.n => F.w s = 1).symm s) = _
        rw [Equiv.sumCompl_symm_apply_of_neg (p := fun s : Fin F.n => F.w s = 1) h]
        rfl
      rw [if_neg h, hγs, ← neg_sub]
      exact (Ideal.neg_mem_iff _).2 (hα ⟨s, h⟩)
  choose ε hεm hεd using fun s => hsqφ _ (htarget s)
  let eqv : Fin F.n ≃ σ := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard])
  refine ⟨eqv, fun k => admissibleParametersExists_L (γ (eqv.symm k)) - ε (eqv.symm k),
    ⟨fun k => ?_, ?_⟩, fun s hs => ?_, fun s hs => ?_⟩
  · rw [seriesMaximalIdeal_eq]
    exact Ideal.sub_mem _ (admissibleParametersExists_L_mem _)
      (Ideal.pow_le_self two_ne_zero (hεm _))
  · have h : (fun k => linearPart (admissibleParametersExists_L (γ (eqv.symm k)) -
        ε (eqv.symm k))) = γ ∘ eqv.symm := by
      funext k
      rw [admissibleParametersExists_linearPart_sub, admissibleParametersExists_linearPart_L,
        admissibleParametersExists_linearPart_sq (hεm _), sub_zero]
      rfl
    rw [h]
    exact hγli.comp _ eqv.symm.injective
  · have h1 := hεd s
    rw [if_pos hs, sub_zero] at h1
    show φ (admissibleParametersExists_L (γ (eqv.symm (eqv s))) - ε (eqv.symm (eqv s))) ∈ F.ideal 1
    rw [Equiv.symm_apply_apply, map_sub]
    exact h1
  · have h1 := hεd s
    rw [if_neg hs] at h1
    show φ (admissibleParametersExists_L (γ (eqv.symm (eqv s))) - ε (eqv.symm (eqv s))) -
      F.φ (MvPowerSeries.X s) ∈ F.ideal 1
    have e : φ (admissibleParametersExists_L (γ (eqv.symm (eqv s))) - ε (eqv.symm (eqv s))) -
        F.φ (MvPowerSeries.X s) =
        φ (admissibleParametersExists_L (γ s)) - F.φ (MvPowerSeries.X s) - φ (ε s) := by
      rw [Equiv.symm_apply_apply, map_sub]
      ring
    rw [e]
    exact h1

end AdmissibleParametersExists

end LocalInvariant

end LargeCharacteristic

end
