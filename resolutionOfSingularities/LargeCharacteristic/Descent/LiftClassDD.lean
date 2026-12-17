import LargeCharacteristic.LocalInvariant.Independence
import LargeCharacteristic.LocalInvariant.RootIdeal
import LargeCharacteristic.LocalInvariant.ImprovementSteps
import LargeCharacteristic.LocalInvariant.LengthBounds
import LargeCharacteristic.Foundations.Cohen
import LargeCharacteristic.Stage.CotangentClasses
import LargeCharacteristic.Stage.Invariant

noncomputable section

namespace LargeCharacteristic

open IsLocalRing

section Monomials

variable {k : Type*} [Field k] {n : ℕ}

theorem liftClassDD_maximalIdeal_le_span (C : Centre (Fin n) k) :
    maximalIdeal (MvPowerSeries (Fin n) k) ≤ Ideal.span (Set.range C.Y) := by
  obtain ⟨ψ, hψ⟩ := (isParameters_iff_isStraightenable C.Y).1 C.isParameters
  intro h hh
  have hψh : ψ h ∈ maximalIdeal (MvPowerSeries (Fin n) k) := by
    rw [mem_maximalIdeal, mem_nonunits_iff] at hh ⊢
    intro hu
    apply hh
    have := hu.map (ψ.symm : MvPowerSeries (Fin n) k →+* MvPowerSeries (Fin n) k)
    simpa using this
  rw [lengthBounds_maximalIdeal_eq_span] at hψh
  have hle : Ideal.span (Set.range (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) k)) ≤
      (Ideal.span (Set.range C.Y)).comap (ψ.symm : MvPowerSeries (Fin n) k →+* MvPowerSeries (Fin n) k) := by
    rw [Ideal.span_le]
    rintro _ ⟨s, rfl⟩
    simp only [SetLike.mem_coe, Ideal.mem_comap]
    have hs : (ψ.symm : MvPowerSeries (Fin n) k →+* MvPowerSeries (Fin n) k)
        (MvPowerSeries.X s) = C.Y s := by
      rw [← hψ s]
      simp
    rw [hs]
    exact Ideal.subset_span ⟨s, rfl⟩
  have := hle hψh
  simpa using this

variable {R : Type*} [CommRing R] (C : Centre (Fin n) k) (φ : MvPowerSeries (Fin n) k →+* R)
  {e : ℕ} (eP : Fin e ≃ {s // 0 < C.w s})

private theorem liftClassDD_map_familyMonomial (b : Fin n →₀ ℕ) :
    φ (familyMonomial C.Y b) = (∏ j, φ (C.Y (eP j)) ^ b (eP j)) *
      ∏ s ∈ Finset.univ.filter (fun s => ¬ 0 < C.w s), φ (C.Y s) ^ b s := by
  classical
  rw [familyMonomial, map_prod]
  simp only [map_pow]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun s => 0 < C.w s)]
  congr 1
  rw [Finset.prod_subtype (Finset.univ.filter fun s => 0 < C.w s) (p := fun s => 0 < C.w s)
    (by simp)]
  exact (Equiv.prod_comp eP (fun x => φ (C.Y x) ^ b x)).symm

private theorem liftClassDD_exponentWeight (b : Fin n →₀ ℕ) :
    exponentWeight C.w b = ∑ j, (b (eP j) : ℝ) * C.w (eP j) := by
  classical
  rw [exponentWeight, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s => 0 < C.w s)]
  have h0 : ∑ s ∈ Finset.univ.filter (fun s => ¬ 0 < C.w s), (b s : ℝ) * C.w s = 0 := by
    refine Finset.sum_eq_zero fun s hs => ?_
    have : C.w s = 0 := le_antisymm (not_lt.1 (Finset.mem_filter.1 hs).2) (C.nonneg s)
    simp [this]
  rw [h0, add_zero, Finset.sum_subtype (Finset.univ.filter fun s => 0 < C.w s)
    (p := fun s => 0 < C.w s) (by simp)]
  exact (Equiv.sum_comp eP (fun x => (b x : ℝ) * C.w x)).symm

theorem liftClassDD_map_ideal (a : ℝ) :
    (C.ideal a).map φ =
      weightedMonomialIdeal (fun j => φ (C.Y (eP j))) (fun j => C.w (eP j)) a := by
  classical
  rw [Centre.ideal, Ideal.map_span, weightedMonomialIdeal]
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
  · rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    rw [liftClassDD_map_familyMonomial C φ eP b]
    refine Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨Finsupp.equivFunOnFinite.symm
      (fun j => b (eP j)), ?_, ?_⟩)
    · rw [liftClassDD_exponentWeight C eP b] at hb
      simpa using hb
    · simp
  · rintro _ ⟨b', hb', rfl⟩
    let b : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm
      (fun s => if h : 0 < C.w s then b' (eP.symm ⟨s, h⟩) else 0)
    have hbP : ∀ j, b (eP j) = b' j := fun j => by
      simp [b, (eP j).2]
    have hbN : ∀ s, ¬ 0 < C.w s → b s = 0 := fun s hs => by
      simp [b, hs]
    refine Ideal.subset_span ⟨familyMonomial C.Y b, ⟨b, ?_, rfl⟩, ?_⟩
    · rw [liftClassDD_exponentWeight C eP b]
      simpa [hbP] using hb'
    · rw [liftClassDD_map_familyMonomial C φ eP b]
      have h1 : ∏ s ∈ Finset.univ.filter (fun s => ¬ 0 < C.w s), φ (C.Y s) ^ b s = 1 :=
        Finset.prod_eq_one fun s hs => by rw [hbN s (Finset.mem_filter.1 hs).2, pow_zero]
      rw [h1, mul_one]
      exact Finset.prod_congr rfl fun j _ => by rw [hbP j]

end Monomials

section Parameters

variable {D : Type*} [CommRing D] [IsLocalRing D] {n : ℕ}
  {φ : MvPowerSeries (Fin n) (ResidueField D) →+* D}

theorem liftClassDD_ringKrullDim (hD : IsClassDD D) (hφ : IsProjection D φ) :
    ringKrullDim D = n := by
  have := hD.isNoetherianRing
  obtain ⟨n₀, ψ, hψ, htfψ⟩ := hD.exists_projection
  exact unmixed_ringKrullDim hφ (unmixed_isTorsionFreeVia hψ htfψ hφ)

theorem liftClassDD_map_mem_maximalIdeal (hφ : IsProjection D φ)
    {h : MvPowerSeries (Fin n) (ResidueField D)} (hh : h ∈ seriesMaximalIdeal (Fin n) (ResidueField D)) :
    φ h ∈ maximalIdeal D := by
  have := hφ.isLocalHom
  rw [mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have h1 := isUnit_of_map_unit φ h hu
  rw [MvPowerSeries.isUnit_iff_constantCoeff, mem_seriesMaximalIdeal.1 hh] at h1
  exact not_isUnit_zero h1

theorem liftClassDD_maximalIdeal_le_series {k : Type*} [Field k] :
    maximalIdeal (MvPowerSeries (Fin n) k) ≤ seriesMaximalIdeal (Fin n) k := by
  intro h hh
  rw [mem_seriesMaximalIdeal]
  by_contra h0
  rw [mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff] at hh
  exact hh (isUnit_iff_ne_zero.2 h0)

theorem liftClassDD_linearIndependent (hD : IsClassDD D) (hφ : IsReductionProjection D φ)
    (C : Centre (Fin n) (ResidueField D)) :
    LinearIndependent (ResidueField D) (fun s => cotClass (φ (C.Y s))) := by
  classical
  have := hD.isNoetherianRing
  have hYm : ∀ s, φ (C.Y s) ∈ maximalIdeal D := fun s =>
    liftClassDD_map_mem_maximalIdeal hφ.isProjection (C.isParameters.mem_maximalIdeal s)
  by_contra hli
  rw [linearIndependent_iff_notMem_span] at hli
  push Not at hli
  obtain ⟨s₀, hs₀⟩ := hli
  set T' : Set D := (fun s => φ (C.Y s)) '' (Set.univ \ {s₀}) with hT'
  have hT'm : T' ⊆ maximalIdeal D := by
    rintro _ ⟨s, -, rfl⟩
    exact hYm s
  have himg : (fun s => cotClass (φ (C.Y s))) '' (Set.univ \ {s₀}) = cotClass '' T' := by
    rw [hT', Set.image_image]
  rw [himg] at hs₀
  have h0 := (cotClass_mem_span_iff hT'm (hYm s₀)).1 hs₀
  have hall : ∀ s, φ (C.Y s) ∈ Ideal.span T' ⊔ maximalIdeal D ^ 2 := by
    intro s
    by_cases hs : s = s₀
    · rw [hs]; exact h0
    · exact Ideal.mem_sup_left (Ideal.subset_span ⟨s, ⟨Set.mem_univ _, hs⟩, rfl⟩)
  have hproj : projectionIdeal D φ ≤ Ideal.span T' ⊔ maximalIdeal D ^ 2 := by
    rw [projectionIdeal, Ideal.span_le]
    rintro _ ⟨s, rfl⟩
    have h1 : MvPowerSeries.X s ∈ Ideal.span (Set.range C.Y) :=
      liftClassDD_maximalIdeal_le_span C (by
        rw [mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff]
        simp)
    have h2 := Ideal.mem_map_of_mem φ h1
    rw [Ideal.map_span] at h2
    refine (Ideal.span_le.2 ?_) h2
    rintro _ ⟨_, ⟨s', rfl⟩, rfl⟩
    exact hall s'
  obtain ⟨N, hN⟩ := hφ.exists_reduction
  have hle : maximalIdeal D ^ (N + 1) ≤
      Ideal.span T' ⊔ maximalIdeal D • maximalIdeal D ^ (N + 1) := by
    calc maximalIdeal D ^ (N + 1) = projectionIdeal D φ * maximalIdeal D ^ N := hN
      _ ≤ (Ideal.span T' ⊔ maximalIdeal D ^ 2) * maximalIdeal D ^ N := Ideal.mul_mono_left hproj
      _ = Ideal.span T' * maximalIdeal D ^ N ⊔ maximalIdeal D ^ 2 * maximalIdeal D ^ N :=
        Ideal.sup_mul _ _ _
      _ ≤ _ := by
        refine sup_le_sup (Ideal.mul_le_inf.trans inf_le_left) (le_of_eq ?_)
        rw [Ideal.smul_eq_mul, ← pow_succ', ← pow_add]
        congr 1
        omega
  have hpow : maximalIdeal D ^ (N + 1) ≤ Ideal.span T' :=
    Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
      (jacobson_eq_maximalIdeal ⊥ bot_ne_top).symm.le hle
  have hmin : maximalIdeal D ∈ (Ideal.span T').minimalPrimes := by
    refine ⟨⟨(maximalIdeal.isMaximal D).isPrime, Ideal.span_le.2 hT'm⟩, ?_⟩
    rintro q ⟨hq, hTq⟩ -
    exact Ideal.IsPrime.le_of_pow_le (hpow.trans hTq)
  have hht := Ideal.height_le_card_of_mem_minimalPrimes_span (Set.toFinite T') hmin
  have hcard : T'.ncard ≤ n - 1 := by
    refine (Set.ncard_image_le (Set.toFinite _)).trans (le_of_eq ?_)
    rw [Set.ncard_sdiff_singleton_of_mem (Set.mem_univ _), Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have hdim : ((maximalIdeal D).height : WithBot ℕ∞) = n := by
    rw [maximalIdeal_height_eq_ringKrullDim, liftClassDD_ringKrullDim hD hφ.isProjection]
  have hn : 0 < n := Fin.pos s₀
  have h3 : (maximalIdeal D).height = n := by exact_mod_cast hdim
  rw [h3] at hht
  have h4 : (n : ℕ∞) ≤ ((n - 1 : ℕ) : ℕ∞) := hht.trans (by exact_mod_cast hcard)
  have h5 : n ≤ n - 1 := by exact_mod_cast h4
  omega

end Parameters

section Basis

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

theorem liftClassDD_exists_completion {n m : ℕ} (y : Fin n → W) (z : Fin m → W)
    (hy : LinearIndependent K y) (hspan : Submodule.span K (Set.range y ∪ Set.range z) = ⊤) :
    ∃ S : Finset (Fin m), LinearIndependent K (Sum.elim y (fun i : S => z i)) ∧
      Submodule.span K (Set.range (Sum.elim y (fun i : S => z i))) = ⊤ := by
  classical
  set F : Fin n ⊕ Fin m → W := Sum.elim y z with hF
  have hs : LinearIndepOn K F (Set.range Sum.inl) :=
    (linearIndepOn_range_iff Sum.inl_injective F).2 (by simpa [hF] using hy)
  obtain ⟨b, -, hsb, hspanb, hli⟩ := exists_linearIndepOn_extension hs (Set.subset_univ _)
  refine ⟨Finset.univ.filter (fun i => Sum.inr i ∈ b), ?_, ?_⟩
  · let gmap : Fin n ⊕ (Finset.univ.filter (fun i => Sum.inr i ∈ b)) → b :=
      Sum.elim (fun j => ⟨Sum.inl j, hsb ⟨j, rfl⟩⟩)
        (fun i => ⟨Sum.inr i.1, (Finset.mem_filter.1 i.2).2⟩)
    have hg : Function.Injective gmap := by
      rintro (j | i) (j' | i') h <;> simp [gmap] at h
      · rw [h]
      · rw [h]
    have hcomp : Sum.elim y (fun i : (Finset.univ.filter (fun i => Sum.inr i ∈ b)) => z i) =
        (fun x : b => F x) ∘ gmap := by
      funext v
      rcases v with j | i <;> rfl
    rw [hcomp]
    exact hli.comp gmap hg
  · rw [eq_top_iff, ← hspan, Submodule.span_le]
    have hsub : F '' b ⊆ Set.range (Sum.elim y
        (fun i : (Finset.univ.filter (fun i => Sum.inr i ∈ b)) => z i)) := by
      rintro _ ⟨v, hv, rfl⟩
      rcases v with j | i
      · exact ⟨Sum.inl j, rfl⟩
      · exact ⟨Sum.inr ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩⟩, rfl⟩
    rintro _ (⟨j, rfl⟩ | ⟨i, rfl⟩)
    · exact Submodule.span_mono hsub (hspanb ⟨Sum.inl j, Set.mem_univ _, rfl⟩)
    · exact Submodule.span_mono hsub (hspanb ⟨Sum.inr i, Set.mem_univ _, rfl⟩)

end Basis

section Decomposition

variable {D : Type*} [CommRing D] [IsLocalRing D] {n : ℕ}
  {φ : MvPowerSeries (Fin n) (ResidueField D) →+* D}

theorem liftClassDD_exists_sub_mem (hφ : IsProjection D φ) (J : Ideal D)
    (hm : maximalIdeal D ≤ J ⊔ (maximalIdeal (MvPowerSeries (Fin n) (ResidueField D))).map φ)
    (d : D) : ∃ v, d - φ v ∈ J := by
  let V := MvPowerSeries (Fin n) (ResidueField D)
  let _ := φ.toAlgebra
  have hfin : Module.Finite V D := hφ.finite
  let Nsub : Submodule V D := LinearMap.range (Algebra.linearMap V D) ⊔ J.restrictScalars V
  have key : (⊤ : Submodule V D) ≤ Nsub ⊔ maximalIdeal V • ⊤ := by
    intro d _
    have hres : d - φ (MvPowerSeries.C (residue D d)) ∈ maximalIdeal D := by
      rw [← residue_eq_zero_iff, map_sub, hφ.residue_apply_C, sub_self]
    obtain ⟨y, hy, w, hw, hyw⟩ := Submodule.mem_sup.1 (hm hres)
    have hd : d = φ (MvPowerSeries.C (residue D d)) + y + w := by
      rw [add_assoc, hyw]; ring
    rw [hd]
    refine Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.add_mem _
      (Submodule.mem_sup_left ⟨MvPowerSeries.C (residue D d), rfl⟩)
      (Submodule.mem_sup_right hy))) (Submodule.mem_sup_right ?_)
    rw [Ideal.smul_top_eq_map]
    exact hw
  have htop := Submodule.le_of_le_smul_of_le_jacobson_bot (Module.Finite.fg_top)
    (jacobson_eq_maximalIdeal ⊥ bot_ne_top).symm.le key
  obtain ⟨a, ⟨v, rfl⟩, y, hy, hay⟩ := Submodule.mem_sup.1 (htop (Submodule.mem_top (x := d)))
  refine ⟨v, ?_⟩
  have : d - φ v = y := by
    rw [← hay]
    show Algebra.linearMap V D v + y - φ v = y
    rw [Algebra.linearMap_apply, RingHom.algebraMap_toAlgebra]
    ring
  rw [this]
  exact hy

end Decomposition

theorem liftClassDD_weightedMonomialIdeal_le_span {R : Type*} [CommRing R] {e : ℕ} (Y : Fin e → R)
    (w : Fin e → ℝ) {a : ℝ} (ha : 0 < a) :
    weightedMonomialIdeal Y w a ≤ Ideal.span (Set.range Y) := by
  rw [weightedMonomialIdeal, Ideal.span_le]
  rintro _ ⟨b, hb, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, b j ≠ 0 := by
    by_contra h
    push Not at h
    simp [h] at hb
    linarith
  obtain ⟨c, hc⟩ : Y j ∣ ∏ j', Y j' ^ b j' :=
    (dvd_pow_self (Y j) hj).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
  rw [SetLike.mem_coe, hc]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, rfl⟩)

theorem liftClassDD_monic_eq {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (P : Polynomial R) (hP : P.Monic) (z : S) (h0 : P.eval₂ φ z = 0) :
    z ^ P.natDegree + ∑ l ∈ Finset.Icc 1 P.natDegree, φ (P.coeff (P.natDegree - l)) *
      z ^ (P.natDegree - l) = 0 := by
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree, map_one,
    one_mul] at h0
  rw [← h0, add_comm]
  congr 1
  refine Finset.sum_nbij' (fun l => P.natDegree - l) (fun i => P.natDegree - i) ?_ ?_ ?_ ?_ ?_
  · intro l hl
    simp only [Finset.mem_Icc] at hl
    simp only [Finset.mem_range]
    omega
  · intro i hi
    simp only [Finset.mem_range] at hi
    simp only [Finset.mem_Icc]
    omega
  · intro l hl
    simp only [Finset.mem_Icc] at hl
    omega
  · intro i hi
    simp only [Finset.mem_range] at hi
    omega
  · intro l _
    rfl

section Main

variable {D : Type*} [CommRing D] [IsLocalRing D] {p : ℕ} [Fact p.Prime]
  [CharP (ResidueField D) p] {N : ℕ} [NeZero N]

theorem liftClassDD_exists (hD : IsClassDD D) (g : Gauge N) (hg : g.Good p)
    (hdim : ringKrullDim D < N) :
    ∃ (m e f : ℕ) (x : Fin m → D) (Y : Fin e → D) (u : Fin f → D) (w : Fin e → ℚ),
      IsInvariantLift (ClassDD.mu D) (ClassDD.dIdeal D g) (ClassDD.pStar D g) x Y u w := by
  classical
  obtain ⟨n, φ, m, x, f, c, C, hφ, hx, hf, hJ⟩ := ClassDD.exists_optimal hD g hg hdim
  have := hD.isNoetherianRing
  obtain ⟨z, hz⟩ : ∃ z : Fin m → D, z = fun i => x i - φ (c i) := ⟨_, rfl⟩
  have hzi : ∀ i, z i = x i - φ (c i) := fun i => by rw [hz]
  have hρ : 0 < projectionRank D φ := hf.deg_eq ▸ f.deg_pos
  have hadm := (LocalInvariant.rootIdeal_admissible_iff hφ.isProjection hf c C).1 hJ.1
  have hadmz : ∀ i, z i ∈ LocalInvariant.rootIdeal hφ.isProjection C 1 := fun i =>
    (hzi i) ▸ hadm.2 i
  have hcard : Fintype.card (Fin n) ≤ N :=
    (LocalInvariant.card_lt_of_isProjection hD hφ.isProjection hdim).le
  choose wq hwq using MonicSystem.IsOptimal.weights_rational f g hcard hJ
  have hmu : ClassDD.mu D = f.deg := by rw [hf.deg_eq, ClassDD.projectionRank_eq_mu hD hφ]
  have hd : ∀ a : ℝ, 0 < a → a ≤ 1 →
      ClassDD.dIdeal D g a = Ideal.span (Set.range z) ⊔ (C.ideal a).map φ := fun a ha ha1 => by
    rw [ClassDD.dIdeal_eq hD g hg hdim hφ hx hf hJ ha ha1, ← hz]
  have hzm : ∀ i, z i ∈ maximalIdeal D := by
    intro i
    have h1 : z i ∈ ClassDD.dIdeal D g 1 := by
      rw [hd 1 one_pos le_rfl]
      exact Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩)
    exact le_maximalIdeal (ClassDD.dIdeal_isPrimary hD g hg hdim one_pos le_rfl).1.ne_top h1
  have hYm : ∀ s, φ (C.Y s) ∈ maximalIdeal D := fun s =>
    liftClassDD_map_mem_maximalIdeal hφ.isProjection (C.isParameters.mem_maximalIdeal s)
  have hVm : ∀ s, C.Y s ∈ maximalIdeal (MvPowerSeries (Fin n) (ResidueField D)) := fun s => by
    rw [mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
      mem_seriesMaximalIdeal.1 (C.isParameters.mem_maximalIdeal s)]
    exact not_isUnit_zero
  have hzle : Ideal.span (Set.range z) ≤ maximalIdeal D :=
    Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hzm i)
  have hmax : maximalIdeal D ≤ Ideal.span (Set.range z ∪ Set.range fun s => φ (C.Y s)) := by
    intro d hdm
    obtain ⟨h, hh⟩ := LocalInvariant.rootIdeal_exists_sub_mem hx c d
    rw [← hz] at hh
    have hφh : φ h ∈ maximalIdeal D := by
      have : φ h = d - (d - φ h) := by ring
      rw [this]
      exact Ideal.sub_mem _ hdm (hzle hh)
    have hhm : h ∈ maximalIdeal (MvPowerSeries (Fin n) (ResidueField D)) := by
      rw [mem_maximalIdeal, mem_nonunits_iff] at hφh ⊢
      exact fun hu => hφh (hu.map φ)
    have h2 := Ideal.mem_map_of_mem φ (liftClassDD_maximalIdeal_le_span C hhm)
    rw [Ideal.map_span, ← Set.range_comp] at h2
    have : d = (d - φ h) + φ h := by ring
    rw [this, Ideal.span_union]
    exact Ideal.add_mem _ (Ideal.mem_sup_left hh) (Ideal.mem_sup_right h2)
  have hT : Set.range z ∪ Set.range (fun s => φ (C.Y s)) ⊆ maximalIdeal D := by
    rintro _ (⟨i, rfl⟩ | ⟨s, rfl⟩)
    exacts [hzm i, hYm s]
  have hTimg : cotClass '' (Set.range z ∪ Set.range fun s => φ (C.Y s)) =
      Set.range (fun s => cotClass (φ (C.Y s))) ∪ Set.range (fun i => cotClass (z i)) := by
    ext v
    simp only [Set.image_union, Set.mem_union, Set.mem_image, Set.mem_range]
    constructor
    · rintro (⟨_, ⟨i, rfl⟩, rfl⟩ | ⟨_, ⟨s, rfl⟩, rfl⟩)
      exacts [Or.inr ⟨i, rfl⟩, Or.inl ⟨s, rfl⟩]
    · rintro (⟨s, rfl⟩ | ⟨i, rfl⟩)
      exacts [Or.inr ⟨_, ⟨s, rfl⟩, rfl⟩, Or.inl ⟨_, ⟨i, rfl⟩, rfl⟩]
  have hspanW : Submodule.span (ResidueField D)
      (Set.range (fun s => cotClass (φ (C.Y s))) ∪ Set.range (fun i => cotClass (z i))) = ⊤ := by
    rw [eq_top_iff]
    rintro v -
    obtain ⟨⟨d, hdm⟩, rfl⟩ := Ideal.toCotangent_surjective (maximalIdeal D) v
    rw [← cotClass_of_mem hdm, ← hTimg]
    exact (cotClass_mem_span_iff hT hdm).2 (Ideal.mem_sup_left (hmax hdm))
  obtain ⟨S, hliS, hspanS⟩ := liftClassDD_exists_completion _ _
    (liftClassDD_linearIndependent hD hφ C) hspanW
  obtain ⟨eP⟩ : Nonempty (Fin (Fintype.card {s // 0 < C.w s}) ≃ {s // 0 < C.w s}) :=
    ⟨(Fintype.equivFin _).symm⟩
  obtain ⟨eU⟩ : Nonempty (Fin (Fintype.card {s // ¬ 0 < C.w s}) ≃ {s // ¬ 0 < C.w s}) :=
    ⟨(Fintype.equivFin _).symm⟩
  obtain ⟨eS⟩ : Nonempty (Fin S.card ≃ S) := ⟨S.equivFin.symm⟩
  obtain ⟨xs, hxs⟩ : ∃ xs : Fin S.card → D, xs = fun k => z (eS k) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : Fin (Fintype.card {s // 0 < C.w s}) → D,
    Y = fun j => φ (C.Y (eP j)) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : Fin (Fintype.card {s // ¬ 0 < C.w s}) → D,
    u = fun j => φ (C.Y (eU j)) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : Fin (Fintype.card {s // 0 < C.w s}) → ℚ, ∀ j, (w j : ℝ) = C.w (eP j) :=
    ⟨fun j => wq (eP j), fun j => (hwq _).symm⟩
  have hI : ∀ a : ℝ, (C.ideal a).map φ = weightedMonomialIdeal Y (fun j => (w j : ℝ)) a := by
    intro a
    rw [show (fun j => (w j : ℝ)) = fun j => C.w (eP j) from funext hw, hY]
    exact liftClassDD_map_ideal C φ eP a
  have hYU : Set.range Y ∪ Set.range u = Set.range fun s => φ (C.Y s) := by
    ext d
    constructor
    · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨_, by rw [hY]⟩
      · exact ⟨_, by rw [hu]⟩
    · rintro ⟨s, rfl⟩
      by_cases hs : 0 < C.w s
      · exact Or.inl ⟨eP.symm ⟨s, hs⟩, by simp [hY]⟩
      · exact Or.inr ⟨eU.symm ⟨s, hs⟩, by simp [hu]⟩
  have hxsz : Set.range xs ⊆ Set.range z := by
    rintro _ ⟨k, rfl⟩
    exact ⟨eS k, by rw [hxs]⟩
  have hspanm : Ideal.span (Set.range xs ∪ Set.range Y ∪ Set.range u) = maximalIdeal D := by
    refine span_eq_maximalIdeal_of_cotClass ?_ ?_
    · rw [Set.union_assoc, hYU]
      rintro _ (⟨k, rfl⟩ | ⟨s, rfl⟩)
      · exact hT (Or.inl (hxsz ⟨k, rfl⟩))
      · exact hYm s
    · rw [eq_top_iff, ← hspanS, Submodule.span_le]
      rintro _ ⟨v | ⟨i, hi⟩, rfl⟩
      · refine Submodule.subset_span ⟨φ (C.Y v), ?_, rfl⟩
        rw [Set.union_assoc, hYU]
        exact Or.inr ⟨v, rfl⟩
      · refine Submodule.subset_span ⟨z i, Or.inl (Or.inl ⟨eS.symm ⟨i, hi⟩, by simp [hxs]⟩), rfl⟩
  have hdec : ∀ i, z i ∈ Ideal.span (Set.range xs) ⊔ (C.ideal 1).map φ := by
    have hmJ : maximalIdeal D ≤ Ideal.span (Set.range xs) ⊔
        (maximalIdeal (MvPowerSeries (Fin n) (ResidueField D))).map φ := by
      rw [← hspanm, Set.union_assoc, hYU, Ideal.span_union]
      refine sup_le_sup_left ?_ _
      rw [Ideal.span_le]
      rintro _ ⟨s, rfl⟩
      exact Ideal.mem_map_of_mem φ (hVm s)
    have hxsR : Ideal.span (Set.range xs) ≤ LocalInvariant.rootIdeal hφ.isProjection C 1 := by
      rw [Ideal.span_le]
      rintro _ ⟨k, rfl⟩
      obtain ⟨i, hi⟩ := hxsz ⟨k, rfl⟩
      rw [← hi]
      exact hadmz i
    intro i
    obtain ⟨v, hv⟩ := liftClassDD_exists_sub_mem hφ.isProjection _ hmJ (z i)
    have hφv : φ v ∈ LocalInvariant.rootIdeal hφ.isProjection C 1 := by
      have : φ v = z i - (z i - φ v) := by ring
      rw [this]
      exact Ideal.sub_mem _ (hadmz i) (hxsR hv)
    have hv1 := (LocalInvariant.rootIdeal_map_mem_iff hφ.isProjection hρ C v 1).1 hφv
    have : z i = (z i - φ v) + φ v := by ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mem_sup_left hv)
      (Ideal.mem_sup_right (Ideal.mem_map_of_mem φ hv1))
  have hef : Fintype.card {s // 0 < C.w s} + Fintype.card {s // ¬ 0 < C.w s} = n := by
    rw [← Fintype.card_sum, Fintype.card_congr (Equiv.sumCompl _), Fintype.card_fin]
  refine ⟨S.card, _, _, xs, Y, u, w, ⟨?_, hspanm, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro j
    have h2 : (0 : ℝ) < (w j : ℝ) := (hw j).symm ▸ (eP j).2
    have h3 : (w j : ℝ) ≤ 1 := (hw j).symm ▸ hadm.1 _
    exact ⟨by exact_mod_cast h2, by exact_mod_cast h3⟩
  · have hfr := finrank_span_eq_card hliS
    rw [hspanS, finrank_top, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe] at hfr
    rw [hfr, add_assoc, hef, add_comm]
  · rw [hef]
    exact liftClassDD_ringKrullDim hD hφ.isProjection
  · intro a ha ha1
    rw [hd a ha ha1, hI a]
    refine le_antisymm (sup_le ?_ le_sup_right) (sup_le_sup_right (Ideal.span_mono hxsz) _)
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have h1 := hdec i
    rw [hI 1] at h1
    have hle : weightedMonomialIdeal Y (fun j => (w j : ℝ)) 1 ≤
        weightedMonomialIdeal Y (fun j => (w j : ℝ)) a := by
      rw [← hI, ← hI]
      exact Ideal.map_mono (C.ideal_antitone ha1)
    exact (sup_le_sup_left hle (Ideal.span (Set.range xs))) h1
  · rw [ClassDD.pStar_eq hD g hg hdim hφ hx hf hJ, ← hz]
    have hplus : C.plusIdeal.map φ = Ideal.span (Set.range Y) := by
      rw [Centre.plusIdeal, Ideal.map_span, hY]
      congr 1
      ext d
      constructor
      · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
        exact ⟨eP.symm ⟨s, hs⟩, by simp⟩
      · rintro ⟨j, rfl⟩
        exact ⟨C.Y (eP j), ⟨eP j, (eP j).2, rfl⟩, rfl⟩
    rw [hplus, Ideal.span_union]
    refine le_antisymm (sup_le ?_ le_sup_right) (sup_le_sup_right (Ideal.span_mono hxsz) _)
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have hle : (C.ideal 1).map φ ≤ Ideal.span (Set.range Y) := by
      rw [hI]
      exact liftClassDD_weightedMonomialIdeal_le_span Y _ one_pos
    exact (sup_le_sup_left hle (Ideal.span (Set.range xs))) (hdec i)
  · intro k
    rw [hmu]
    refine ⟨fun l => φ ((Polynomial.taylor (c (eS k)) (f.f (eS k))).coeff (f.deg - l)), ?_, ?_⟩
    · intro l hl1 hl
      rw [← hI]
      exact Ideal.mem_map_of_mem φ (hJ.1.2 _ l hl1 hl)
    · have hmon : (Polynomial.taylor (c (eS k)) (f.f (eS k))).Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff_taylor]
        exact f.monic _
      have hdeg : (Polynomial.taylor (c (eS k)) (f.f (eS k))).natDegree = f.deg := by
        rw [Polynomial.natDegree_taylor, f.natDegree_eq]
      have h0 : (Polynomial.taylor (c (eS k)) (f.f (eS k))).eval₂ φ (z (eS k)) = 0 := by
        rw [Polynomial.taylor_apply, Polynomial.eval₂_comp, Polynomial.eval₂_add,
          Polynomial.eval₂_X, Polynomial.eval₂_C, hzi, sub_add_cancel]
        exact LocalInvariant.improvement_eval₂_eq_zero hD hφ.isProjection (hf.map_eq _)
      have h5 := liftClassDD_monic_eq φ _ hmon _ h0
      rw [hdeg] at h5
      rw [hxs]
      exact h5

end Main

end LargeCharacteristic

end
