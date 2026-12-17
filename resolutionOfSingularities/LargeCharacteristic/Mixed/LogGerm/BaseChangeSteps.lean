import LargeCharacteristic.Mixed.LogGerm.Optimal
import LargeCharacteristic.Mixed.LogGerm.BaseChangeFlat
import LargeCharacteristic.LocalInvariant.BaseChangeSemicontinuity
import LargeCharacteristic.Mixed.LogDescent.GenericLogBaseChange
import LargeCharacteristic.Mixed.LogGerm.BaseChangeStratum
import LargeCharacteristic.Mixed.LogGerm.BaseChangeSolvable

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

section Steps

variable {O₁ O₂ D₁ D₂ : Type u} [CommRing O₁] [CommRing O₂] [CommRing D₁] [CommRing D₂]
  [IsLocalRing O₁] [IsLocalRing O₂] [IsLocalRing D₁] [IsLocalRing D₂] {p₀ N₀ : ℕ} [NeZero N₀]
  {s : ℕ}

private theorem logBaseChangeLevel_of_nonpos {R : Type*} [CommRing R] {n : ℕ} (z : Fin n → R)
    (ω : Fin n → ℝ) {a : ℝ} (ha : a ≤ 0) (y : R) : y ∈ valuativeLevel z ω a := by
  intro v _ h0 r hr _
  refine le_trans ?_ (h0 y)
  rw [← WithTop.coe_zero, WithTop.coe_le_coe]
  exact mul_nonpos_of_nonpos_of_nonneg ha hr

private theorem logBaseChangeLevel_anti {R : Type*} [CommRing R] {n : ℕ} (z : Fin n → R)
    (ω : Fin n → ℝ) {a a' : ℝ} (h : a' ≤ a) : valuativeLevel z ω a ≤ valuativeLevel z ω a' := by
  intro g hg v hv h0 r hr hz
  exact le_trans (WithTop.coe_le_coe.mpr (mul_le_mul_of_nonneg_right h hr)) (hg v hv h0 r hr hz)

private theorem logBaseChangeLevel_mono {R : Type*} [CommRing R] {n : ℕ} (z : Fin n → R)
    {ω ω' : Fin n → ℝ} (h : ∀ i, ω i ≤ ω' i) (a : ℝ) :
    valuativeLevel z ω a ≤ valuativeLevel z ω' a := by
  intro g hg v hv h0 r hr hz
  exact hg v hv h0 r hr fun i =>
    le_trans (WithTop.coe_le_coe.mpr (mul_le_mul_of_nonneg_right (h i) hr)) (hz i)

private theorem logBaseChangeLevel_int_iff {R : Type*} [CommRing R] {n : ℕ} (z : Fin n → R)
    (ν : Fin n → ℕ) (b : ℝ) (y : R) :
    y ∈ valuativeLevel z (fun i => (ν i : ℝ)) b ↔
      ∀ k M : ℕ, 0 < M → (k : ℝ) / M < b →
        y ∈ valuativeLevel z (fun i => ((M * ν i : ℕ) : ℝ)) (k : ℝ) := by
  have hsm : ∀ (k M : ℕ), 0 < M → valuativeLevel z (fun i => ((M * ν i : ℕ) : ℝ)) (k : ℝ) =
      valuativeLevel z (fun i => (ν i : ℝ)) ((k : ℝ) / M) := by
    intro k M hM
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    rw [← valuativeLevel_smul_weights z _ _ hM']
    congr 1
    funext i
    simp [Pi.smul_apply, smul_eq_mul]
  constructor
  · intro hy k M hM hk
    rw [hsm k M hM]
    exact logBaseChangeLevel_anti z _ hk.le hy
  · intro h
    rw [valuativeLevel_eq_iInf, Submodule.mem_iInf]
    intro b'
    rw [Submodule.mem_iInf]
    intro hb'
    rcases le_or_gt b 0 with hb | hb
    · exact logBaseChangeLevel_of_nonpos z _ (by linarith) y
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt hb' hb)
      have hq0 : (0 : ℝ) < q := lt_of_le_of_lt (le_max_right _ _) hq1
      have hq0' : 0 < q := by exact_mod_cast hq0
      have hnum : (0 : ℤ) < q.num := Rat.num_pos.mpr hq0'
      have hqeq : ((q.num.natAbs : ℕ) : ℝ) / (q.den : ℕ) = (q : ℝ) := by
        rw [Rat.cast_def]
        congr 1
        rw [Nat.cast_natAbs, abs_of_pos hnum]
      have hy := h q.num.natAbs q.den q.pos (by rw [hqeq]; exact hq2)
      rw [hsm _ _ q.pos, hqeq] at hy
      exact logBaseChangeLevel_anti z _ (le_trans (le_max_left _ _) hq1.le) hy

private theorem logBaseChangeLevel_real_iff {R : Type*} [CommRing R] [IsLocalRing R] [IsReduced R]
    [IsNoetherianRing R] {n : ℕ} (z : Fin n → R) (hz : ∀ i, z i ∈ maximalIdeal R)
    (ω : Fin n → ℝ) (hω : ∀ i, 0 ≤ ω i) (a : ℝ) (y : R) :
    y ∈ valuativeLevel z ω a ↔
      ∀ (ν : Fin n → ℕ) (N : ℕ), 0 < N → (∀ i, ω i < (ν i : ℝ) / N) →
        y ∈ valuativeLevel z (fun i => (ν i : ℝ)) (a * N) := by
  have hsm : ∀ (ν : Fin n → ℕ) (N : ℕ), 0 < N → valuativeLevel z (fun i => (ν i : ℝ)) (a * N) =
      valuativeLevel z (fun i => (ν i : ℝ) / N) a := by
    intro ν N hN
    have hN' : (0 : ℝ) < 1 / N := by positivity
    rw [show (fun i => (ν i : ℝ) / N) = (1 / (N : ℝ)) • fun i => (ν i : ℝ) by
      funext i; simp [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]]
    rw [valuativeLevel_smul_weights z _ _ hN']
    congr 1
    field_simp
  constructor
  · intro hy ν N hN hν
    rw [hsm ν N hN]
    exact logBaseChangeLevel_mono z (fun i => (hν i).le) a hy
  · intro h
    rw [logLevel_eq_iInf z hz ω hω, Submodule.mem_iInf]
    intro ω'
    rw [Submodule.mem_iInf]
    intro hω'
    have hgap : ∀ i, ∃ N : ℕ, 1 / ((N : ℝ) + 1) < ω' i - ω i := fun i =>
      exists_nat_one_div_lt (sub_pos.mpr (hω' i))
    choose Ni hNi using hgap
    set N : ℕ := (∑ i, Ni i) + 1 with hNdef
    have hN : 0 < N := Nat.succ_pos _
    have hNle : ∀ i, 1 / (N : ℝ) ≤ 1 / ((Ni i : ℝ) + 1) := by
      intro i
      apply one_div_le_one_div_of_le (by positivity)
      have : Ni i ≤ ∑ j, Ni j := Finset.single_le_sum (fun j _ => Nat.zero_le (Ni j))
        (Finset.mem_univ i)
      rw [hNdef]
      push_cast
      exact_mod_cast Nat.add_le_add_right this 1
    let ν : Fin n → ℕ := fun i => ⌊ω i * N⌋₊ + 1
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hν1 : ∀ i, ω i < (ν i : ℝ) / N := by
      intro i
      rw [lt_div_iff₀ hNpos]
      simp only [ν]
      push_cast
      exact Nat.lt_floor_add_one _
    have hν2 : ∀ i, (ν i : ℝ) / N ≤ ω' i := by
      intro i
      rw [div_le_iff₀ hNpos]
      simp only [ν]
      push_cast
      have h1 : (⌊ω i * N⌋₊ : ℝ) ≤ ω i * N := Nat.floor_le (mul_nonneg (hω i) hNpos.le)
      have h2 : 1 / (N : ℝ) < ω' i - ω i := lt_of_le_of_lt (hNle i) (hNi i)
      rw [div_lt_iff₀ hNpos] at h2
      nlinarith
    have hy := h ν N hN hν1
    rw [hsm ν N hN] at hy
    exact logBaseChangeLevel_mono z hν2 a hy

theorem logBaseChangeSteps_level [IsNoetherianRing D₁] [IsNoetherianRing D₂] [IsReduced D₁]
    [IsReduced D₂] (θ : D₁ →+* D₂) [IsLocalHom θ] (hθ : θ.Flat) {n : ℕ} (z : Fin n → D₁)
    (hz : ∀ i, z i ∈ maximalIdeal D₁) (ω : Fin n → ℝ) (hω : ∀ i, 0 ≤ ω i) (a : ℝ) (y : D₁) :
    θ y ∈ valuativeLevel (fun i => θ (z i)) ω a ↔ y ∈ valuativeLevel z ω a := by
  have hint : ∀ (ν : Fin n → ℕ) (k : ℕ),
      θ y ∈ valuativeLevel (fun i => θ (z i)) (fun i => (ν i : ℝ)) (k : ℝ) ↔
        y ∈ valuativeLevel z (fun i => (ν i : ℝ)) (k : ℝ) := by
    intro ν k
    let _ : Algebra D₁ D₂ := θ.toAlgebra
    have : Module.Flat D₁ D₂ := hθ
    have : IsLocalHom (algebraMap D₁ D₂) := ‹IsLocalHom θ›
    have : Module.FaithfullyFlat D₁ D₂ := Module.FaithfullyFlat.of_flat_of_isLocalHom
    have h := valuativeLevel_comap_of_faithfullyFlat (D' := D₂) z ν k
    rw [← h, Ideal.mem_comap]
    rfl
  have hreal : ∀ (ν : Fin n → ℕ) (b : ℝ),
      θ y ∈ valuativeLevel (fun i => θ (z i)) (fun i => (ν i : ℝ)) b ↔
        y ∈ valuativeLevel z (fun i => (ν i : ℝ)) b := by
    intro ν b
    rw [logBaseChangeLevel_int_iff, logBaseChangeLevel_int_iff]
    exact forall₂_congr fun k M => imp_congr_right fun _ => imp_congr_right fun _ =>
      hint (fun i => M * ν i) k
  have hz₂ : ∀ i, θ (z i) ∈ maximalIdeal D₂ := fun i =>
    (mem_maximalIdeal _).mpr fun hu => (mem_maximalIdeal _).mp (hz i) (isUnit_of_map_unit θ _ hu)
  rw [logBaseChangeLevel_real_iff _ hz₂ ω hω, logBaseChangeLevel_real_iff z hz ω hω]
  exact forall₂_congr fun ν N => imp_congr_right fun _ => imp_congr_right fun _ =>
    hreal ν (a * N)

private theorem logBaseChangeStepsBcs1_range_append {α : Type*} {m n : ℕ} (f : Fin m → α)
    (g : Fin n → α) : Set.range (Fin.append f g) = Set.range f ∪ Set.range g := by
  ext y
  constructor
  · rintro ⟨i, rfl⟩
    induction i using Fin.addCases with
    | left i => exact Or.inl ⟨i, by simp⟩
    | right i => exact Or.inr ⟨i, by simp⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨Fin.castAdd n i, by simp⟩
    · exact ⟨Fin.natAdd m i, by simp⟩

private theorem logBaseChangeStepsBcs1_level_map {A B : Type*} [CommRing A] [CommRing B]
    (ψ : A →+* B) (hψ : ∀ Q ∈ minimalPrimes B, Q.comap ψ ∈ minimalPrimes A) {n : ℕ}
    (z : Fin n → A) (ω : Fin n → ℝ) (a : ℝ) {y : A} (hy : y ∈ valuativeLevel z ω a) :
    ψ y ∈ valuativeLevel (fun i => ψ (z i)) ω a := by
  intro v hv h0 r hr hz
  have hsupp : (v.comap ψ).supp = v.supp.comap ψ := by
    ext x
    rw [AddValuation.mem_supp_iff, Ideal.mem_comap, AddValuation.mem_supp_iff]
    rfl
  exact hy (v.comap ψ) (by rw [hsupp]; exact hψ _ hv) (fun h => h0 (ψ h)) r hr (fun i => hz i)

private theorem logBaseChangeStepsBcs1_comap_minimal {D₁ D₂ : Type*} [CommRing D₁] [CommRing D₂]
    (θ : D₁ →+* D₂) (hθ : θ.Flat) (I₁ : Ideal D₁) (I₂ : Ideal D₂) (hle : I₁ ≤ I₂.comap θ)
    (hrad : I₂ ≤ (I₁.map θ).radical) (Q : Ideal (D₂ ⧸ I₂)) (hQ : Q ∈ minimalPrimes (D₂ ⧸ I₂)) :
    Q.comap (Ideal.quotientMap I₂ θ hle) ∈ minimalPrimes (D₁ ⧸ I₁) := by
  let _ : Algebra D₁ D₂ := θ.toAlgebra
  have : Module.Flat D₁ D₂ := hθ
  have hQp : Q.IsPrime := hQ.1.1
  set ψ := Ideal.quotientMap I₂ θ hle with hψ
  refine ⟨⟨Ideal.IsPrime.comap ψ, bot_le⟩, ?_⟩
  rintro P' ⟨hP'p, -⟩ hP'le
  set Qt := Q.comap (Ideal.Quotient.mk I₂) with hQt
  set Pt' := P'.comap (Ideal.Quotient.mk I₁) with hPt'
  set Pt := Qt.comap θ with hPt
  have hPt_eq : Pt = (Q.comap ψ).comap (Ideal.Quotient.mk I₁) := by
    rw [hPt, hQt, Ideal.comap_comap, Ideal.comap_comap]
    congr 1
  have : Qt.IsPrime := Ideal.IsPrime.comap _
  have : Pt'.IsPrime := Ideal.IsPrime.comap _
  have : Pt.IsPrime := Ideal.IsPrime.comap _
  have hPP : Pt' ≤ Pt := by
    rw [hPt_eq]
    exact Ideal.comap_mono hP'le
  have : Qt.LiesOver Pt := ⟨rfl⟩
  obtain ⟨Qt', hQQ, hQt'p, hlo⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := Pt') (q := Pt) Qt hPP
  have hunder : Qt'.comap θ = Pt' := (hlo.over).symm
  have hI₁ : I₁ ≤ Pt' := by
    intro y hy
    rw [hPt', Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hy]
    exact P'.zero_mem
  have hI₂ : I₂ ≤ Qt' := by
    refine le_trans hrad ((Ideal.IsPrime.radical_le_iff hQt'p).mpr ?_)
    rw [Ideal.map_le_iff_le_comap, hunder]
    exact hI₁
  have hQ'p : (Qt'.map (Ideal.Quotient.mk I₂)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hI₂)
  have hQ'le : Qt'.map (Ideal.Quotient.mk I₂) ≤ Q := Ideal.map_le_iff_le_comap.mpr hQQ
  have hQQ' : Q ≤ Qt'.map (Ideal.Quotient.mk I₂) := hQ.2 ⟨hQ'p, bot_le⟩ hQ'le
  have hQtQt' : Qt ≤ Qt' := by
    have h1 := Ideal.comap_mono (f := Ideal.Quotient.mk I₂) hQQ'
    rwa [Ideal.comap_map_mk hI₂] at h1
  have hPtPt' : Pt ≤ Pt' := by
    rw [hPt, ← hunder]
    exact Ideal.comap_mono hQtQt'
  intro x hx
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hy : y ∈ Pt := by rw [hPt_eq]; exact hx
  exact hPtPt' hy

private theorem logBaseChangeStepsBcs1_lift_core {D₁ D₂ : Type u} [CommRing D₁] [CommRing D₂]
    [IsLocalRing D₁] [IsLocalRing D₂] {s N : ℕ} (g : Gauge N) (θ : D₁ →+* D₂) (hθ : θ.Flat)
    (e₁ : Fin s → D₁) (hc : logInv1 D₂ (fun j => θ (e₁ j)) g = logInv1 D₁ e₁ g) {r : ℕ}
    (v : Fin r → D₂) (hv : maximalIdeal D₂ = (maximalIdeal D₁).map θ ⊔ Ideal.span (Set.range v))
    (hdim : ringKrullDim D₂ = ringKrullDim D₁ + (r : WithBot ℕ∞))
    {m a f : ℕ} {x : Fin m → D₁} {Y : Fin a → D₁} {u : Fin f → D₁} {w : Fin a → ℚ}
    (hL : IsLogGermLift (e := e₁) g x Y u w) :
    IsLogGermLift (e := fun j => θ (e₁ j)) g (fun i => θ (x i)) (fun j => θ (Y j))
      (Fin.append (fun k => θ (u k)) v) w := by
  obtain ⟨hspan, hdim1, hw, hpsi, hx⟩ := hL
  have hmap : (Ideal.span (Set.range e₁)).map θ = Ideal.span (Set.range fun j => θ (e₁ j)) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  have hle : (Ideal.span (Set.range e₁)).radical ≤
      (Ideal.span (Set.range fun j => θ (e₁ j))).radical.comap θ := by
    intro y hy
    rw [Ideal.mem_comap]
    obtain ⟨n, hn⟩ := hy
    refine ⟨n, ?_⟩
    rw [← map_pow, ← hmap]
    exact Ideal.mem_map_of_mem θ hn
  have hrad : (Ideal.span (Set.range fun j => θ (e₁ j))).radical ≤
      ((Ideal.span (Set.range e₁)).radical.map θ).radical := by
    rw [← hmap]
    exact Ideal.radical_mono (Ideal.map_mono Ideal.le_radical)
  refine ⟨?_, ?_, hw, by rw [hc]; exact hpsi, ?_⟩
  · rw [hv, ← hspan, Ideal.map_span, logBaseChangeStepsBcs1_range_append, ← Ideal.span_union]
    congr 1
    ext y
    simp only [Set.mem_union, Set.mem_range, Set.mem_image]
    constructor
    · rintro (((⟨i, rfl⟩ | ⟨i, rfl⟩) | (⟨i, rfl⟩ | ⟨i, rfl⟩)) | ⟨i, rfl⟩)
      · exact Or.inl ⟨x i, Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)), rfl⟩
      · exact Or.inl ⟨Y i, Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)), rfl⟩
      · exact Or.inl ⟨u i, Or.inl (Or.inr ⟨i, rfl⟩), rfl⟩
      · exact Or.inr ⟨i, rfl⟩
      · exact Or.inl ⟨e₁ i, Or.inr ⟨i, rfl⟩, rfl⟩
    · rintro (⟨z, (((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩), rfl⟩ | ⟨i, rfl⟩)
      · exact Or.inl (Or.inl (Or.inl ⟨i, rfl⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))
      · exact Or.inl (Or.inr (Or.inl ⟨i, rfl⟩))
      · exact Or.inr ⟨i, rfl⟩
      · exact Or.inl (Or.inr (Or.inr ⟨i, rfl⟩))
  · rw [hdim, hdim1, ← Nat.cast_add]
    congr 1
    omega
  · intro i
    have hmin : ∀ Q ∈ minimalPrimes (logStratum D₂ fun j => θ (e₁ j)),
        Q.comap (Ideal.quotientMap _ θ hle) ∈ minimalPrimes (logStratum D₁ e₁) :=
      fun Q hQ => logBaseChangeStepsBcs1_comap_minimal θ hθ _ _ hle hrad Q hQ
    have h := logBaseChangeStepsBcs1_level_map (Ideal.quotientMap _ θ hle) hmin _ _ 1 (hx i)
    simpa only [logStratumMk, Ideal.quotientMap_mk] using h

private theorem logBaseChangeStepsBcs1_mk_mem_max {O : Type*} [CommRing O] [IsLocalRing O]
    (I : Ideal O) (hI : I ≤ maximalIdeal O) [IsLocalRing (O ⧸ I)] {x : O}
    (hx : x ∈ maximalIdeal O) : Ideal.Quotient.mk I x ∈ maximalIdeal (O ⧸ I) := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp hu
  obtain ⟨w', rfl⟩ := Ideal.Quotient.mk_surjective w
  rw [← map_mul, ← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq] at hw
  have h1 : x * w' ∈ maximalIdeal O := Ideal.mul_mem_right _ _ hx
  have h2 : (1 : O) = x * w' - (x * w' - 1) := by ring
  exact (maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).mpr
    (h2 ▸ Ideal.sub_mem _ h1 (hI hw)))

private theorem logBaseChangeStepsBcs1_max_le_map {O : Type*} [CommRing O] [IsLocalRing O]
    (I : Ideal O) [IsLocalRing (O ⧸ I)] :
    maximalIdeal (O ⧸ I) ≤ (maximalIdeal O).map (Ideal.Quotient.mk I) := by
  intro y hy
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine Ideal.mem_map_of_mem _ ?_
  rw [mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  exact (mem_maximalIdeal _).mp hy (hu.map _)

private theorem logBaseChangeStepsBcs1_krull {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (J : Ideal R) {x : R}
    (hx : ∀ j : ℕ, x ∈ J ⊔ maximalIdeal R ^ j) : x ∈ J := by
  have hbot := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := R ⧸ J) (maximalIdeal R)
    (maximalIdeal.isMaximal R).ne_top
  have hmem : (Ideal.Quotient.mk J x : R ⧸ J) ∈ (⊥ : Submodule R (R ⧸ J)) := by
    rw [← hbot, Submodule.mem_iInf]
    intro j
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (hx j)
    rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_add]
    have : (Ideal.Quotient.mk J b : R ⧸ J) = b • (1 : R ⧸ J) := by
      rw [Algebra.smul_def, mul_one]
      rfl
    rw [this]
    exact Submodule.smul_mem_smul hb Submodule.mem_top
  rw [Submodule.mem_bot] at hmem
  exact Ideal.Quotient.eq_zero_iff_mem.mp hmem

private theorem logBaseChangeStepsBcs1_height_le {O B : Type*} [CommRing O] [CommRing B]
    [IsLocalRing O] [IsLocalRing B] [IsNoetherianRing B] {ι : O →+* B}
    (hι : LocalInvariant.IsLocalCompletion ι) (I : Ideal O) (hI : I ≤ maximalIdeal O)
    [IsLocalRing (O ⧸ I)] [IsNoetherianRing (O ⧸ I)] :
    (maximalIdeal (O ⧸ I)).height ≤
      ((maximalIdeal B).map (Ideal.Quotient.mk (I.map ι))).height := by
  classical
  set J := I.map ι with hJdef
  set π := Ideal.Quotient.mk J with hπ
  set Pb := (maximalIdeal B).map π with hPb
  have hm1 : (maximalIdeal B).comap ι = maximalIdeal O := by
    have h := hι.comap_pow 1
    rwa [pow_one, pow_one] at h
  have hJ : J ≤ maximalIdeal B := by
    rw [hJdef, Ideal.map_le_iff_le_comap, hm1]
    exact hI
  have hkerπ : RingHom.ker π = J := Ideal.mk_ker
  have hPbp : Pb.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rw [hkerπ]; exact hJ)
  have hcomPb : Pb.comap π = maximalIdeal B := by
    rw [hPb, Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, hkerπ]
    exact sup_eq_left.mpr hJ
  obtain ⟨U, hU, hUcard⟩ := Ideal.exists_finset_card_eq_height_of_isNoetherianRing Pb
  rw [← hUcard]
  have hrad : Pb ≤ (Ideal.span (U : Set (B ⧸ J))).radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf ?_
    rintro Q ⟨hUQ, hQ⟩
    obtain ⟨Q₀, hQ₀, hQ₀Q⟩ := Ideal.exists_minimalPrimes_le hUQ
    have hQ₀p : Q₀.IsPrime := hQ₀.1.1
    have hQ₀P : Q₀ ≤ Pb := by
      rw [← Ideal.map_comap_of_surjective π Ideal.Quotient.mk_surjective Q₀, hPb]
      exact Ideal.map_mono (le_maximalIdeal (Ideal.IsPrime.comap π).ne_top)
    exact (hU.2 hQ₀.1 hQ₀P).trans hQ₀Q
  obtain ⟨K, hK⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian Pb)
  let yf : B ⧸ J → B := fun τ => (Ideal.Quotient.mk_surjective τ).choose
  have hyf : ∀ τ, π (yf τ) = τ := fun τ => (Ideal.Quotient.mk_surjective τ).choose_spec
  let zf : B ⧸ J → O := fun τ =>
    (hι.surjective_mod_pow (K + 1) (Ideal.Quotient.mk _ (yf τ))).choose
  have hzf : ∀ τ, ι (zf τ) - yf τ ∈ maximalIdeal B ^ (K + 1) := fun τ => by
    have h := (hι.surjective_mod_pow (K + 1) (Ideal.Quotient.mk _ (yf τ))).choose_spec
    rw [RingHom.comp_apply, Ideal.Quotient.eq] at h
    exact h
  let Z : Finset (O ⧸ I) := U.image fun τ => Ideal.Quotient.mk I (zf τ)
  have hZcard : Z.card ≤ U.card := Finset.card_image_le

  set J₀ : Ideal O := Ideal.span (zf '' (U : Set (B ⧸ J))) ⊔ I with hJ₀
  have hJ₀map : J₀.map ι = Ideal.span ((fun τ => ι (zf τ)) '' (U : Set (B ⧸ J))) ⊔ J := by
    rw [hJ₀, Ideal.map_sup, Ideal.map_span, Set.image_image]
  have hstep1 : maximalIdeal B ^ K ≤ J₀.map ι := by
    have hspanU : Ideal.span (U : Set (B ⧸ J)) = (Ideal.span (yf '' (U : Set (B ⧸ J)))).map π := by
      rw [Ideal.map_span, Set.image_image]
      congr 1
      ext τ
      simp [hyf]
    have h1 : maximalIdeal B ^ K ≤ Ideal.span (yf '' (U : Set (B ⧸ J))) ⊔ J := by
      intro x hx
      have hx' : π x ∈ Pb ^ K := by
        rw [hPb, ← Ideal.map_pow]
        exact Ideal.mem_map_of_mem π hx
      have hx'' := hK hx'
      rw [hspanU] at hx''
      have h2 := Ideal.mem_comap.mpr hx''
      rwa [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, hkerπ] at h2
    have h3 : Ideal.span (yf '' (U : Set (B ⧸ J))) ⊔ J ≤
        J₀.map ι ⊔ maximalIdeal B • maximalIdeal B ^ K := by
      refine sup_le ?_ ?_
      · rw [Ideal.span_le]
        rintro _ ⟨τ, hτ, rfl⟩
        have he : yf τ = ι (zf τ) - (ι (zf τ) - yf τ) := by ring
        rw [he]
        refine Ideal.sub_mem _ (Ideal.mem_sup_left ?_) (Ideal.mem_sup_right ?_)
        · rw [hJ₀map]
          exact Ideal.mem_sup_left (Ideal.subset_span ⟨τ, hτ, rfl⟩)
        · rw [Ideal.smul_eq_mul, ← pow_succ']
          exact hzf τ
      · rw [hJ₀map]
        exact le_sup_of_le_left le_sup_right
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
      (by rw [jacobson_eq_maximalIdeal ⊥ bot_ne_top]) (h1.trans h3)

  have hstep2 : ∀ j : ℕ, maximalIdeal O ^ K ≤ J₀ ⊔ maximalIdeal O ^ j := by
    intro j a ha
    have hιa : ι a ∈ J₀.map ι := by
      apply hstep1
      rw [← Ideal.mem_comap, hι.comap_pow K]
      exact ha
    set φ := (Ideal.Quotient.mk (maximalIdeal B ^ j)).comp ι with hφ
    have hφs : Function.Surjective φ := hι.surjective_mod_pow j
    have hker : RingHom.ker φ = maximalIdeal O ^ j := by
      rw [hφ, ← RingHom.comap_ker, Ideal.mk_ker, hι.comap_pow j]
    have h1 : φ a ∈ J₀.map φ := by
      rw [hφ, ← Ideal.map_map]
      exact Ideal.mem_map_of_mem _ hιa
    have h2 := Ideal.mem_comap.mpr h1
    rwa [Ideal.comap_map_of_surjective' _ hφs, hker] at h2

  have hZspan : J₀.map (Ideal.Quotient.mk I) = Ideal.span (Z : Set (O ⧸ I)) := by
    rw [hJ₀, Ideal.map_sup, Ideal.map_quotient_self, sup_bot_eq, Ideal.map_span, Set.image_image]
    simp [Z]
  have hmm : (maximalIdeal O).map (Ideal.Quotient.mk I) ≤ maximalIdeal (O ⧸ I) := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    exact logBaseChangeStepsBcs1_mk_mem_max I hI hx
  have hstep3 : maximalIdeal (O ⧸ I) ^ K ≤ Ideal.span (Z : Set (O ⧸ I)) := by
    intro y hy
    refine logBaseChangeStepsBcs1_krull _ fun j => ?_
    have h1 : maximalIdeal (O ⧸ I) ^ K ≤ ((maximalIdeal O) ^ K).map (Ideal.Quotient.mk I) := by
      rw [Ideal.map_pow]
      exact Ideal.pow_right_mono (logBaseChangeStepsBcs1_max_le_map I) K
    have h2 := Ideal.map_mono (f := Ideal.Quotient.mk I) (hstep2 j) (h1 hy)
    rw [Ideal.map_sup, hZspan, Ideal.map_pow] at h2
    exact (sup_le_sup_left (Ideal.pow_right_mono hmm j) _) h2

  have hmin : maximalIdeal (O ⧸ I) ∈ (Ideal.span (Z : Set (O ⧸ I))).minimalPrimes := by
    refine ⟨⟨(maximalIdeal.isMaximal _).isPrime, ?_⟩, ?_⟩
    · rw [Ideal.span_le]
      intro w hw
      obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hw
      refine logBaseChangeStepsBcs1_mk_mem_max I hI ?_
      rw [← hm1, Ideal.mem_comap]
      have hyτ : yf τ ∈ maximalIdeal B := by
        rw [← hcomPb, Ideal.mem_comap, hyf]
        exact hU.1.2 (Ideal.subset_span hτ)
      have he : ι (zf τ) = (ι (zf τ) - yf τ) + yf τ := by ring
      rw [he]
      exact Ideal.add_mem _ (Ideal.pow_le_self (Nat.succ_ne_zero K) (hzf τ)) hyτ
    · rintro Q ⟨hQp, hZQ⟩ -
      intro x hx
      have hxK : x ^ K ∈ Q := hZQ (hstep3 (Ideal.pow_mem_pow hx K))
      exact hQp.mem_of_pow_mem K hxK
  calc (maximalIdeal (O ⧸ I)).height ≤ Z.card :=
        Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin
    _ ≤ U.card := by exact_mod_cast hZcard

private theorem logBaseChangeStepsBcs1_fibre_fs {O₁ O₂ D₁ D₂ : Type u} [CommRing O₁] [CommRing O₂]
    [CommRing D₁] [CommRing D₂] [IsLocalRing O₁] [IsLocalRing O₂] [IsLocalRing D₁] [IsLocalRing D₂]
    [IsNoetherianRing D₁] [IsNoetherianRing D₂] (ρ : O₁ →+* O₂) [IsLocalHom ρ]
    {ι₁ : O₁ →+* D₁} (hι₁ : LocalInvariant.IsLocalCompletion ι₁)
    {ι₂ : O₂ →+* D₂} (hι₂ : LocalInvariant.IsLocalCompletion ι₂)
    {θ : D₁ →+* D₂} (hθ : θ.comp ι₁ = ι₂.comp ρ) (hθf : θ.Flat)
    (hS : IsRegularLocalRing (O₂ ⧸ (maximalIdeal O₁).map ρ)) :
    ∃ (r : ℕ) (v : Fin r → D₂),
      maximalIdeal D₂ = (maximalIdeal D₁).map θ ⊔ Ideal.span (Set.range v) ∧
        ringKrullDim D₂ = ringKrullDim D₁ + (r : WithBot ℕ∞) := by
  classical
  set I := (maximalIdeal O₁).map ρ with hIdef
  have : IsLocalRing (O₂ ⧸ I) := inferInstance
  have : IsNoetherianRing (O₂ ⧸ I) := inferInstance
  have hIm : I ≤ maximalIdeal O₂ := by
    rw [hIdef, Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap]
    exact map_nonunit ρ a ha
  have hm₁ := LocalInvariant.baseChange_map_maximalIdeal_of_isLocalCompletion hι₁
  have hm₂ := LocalInvariant.baseChange_map_maximalIdeal_of_isLocalCompletion hι₂
  have hker : I.map ι₂ = (maximalIdeal D₁).map θ := by
    show ((maximalIdeal O₁).map ρ).map ι₂ = _
    rw [← hm₁, Ideal.map_map, Ideal.map_map, hθ]
  obtain ⟨T, hTcard, hTspan⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
    (IsNoetherian.noetherian (maximalIdeal (O₂ ⧸ I)))
  let t : Fin T.card → O₂ ⧸ I := fun i => (T.equivFin.symm i : O₂ ⧸ I)
  have hrange : Set.range t = (T : Set (O₂ ⧸ I)) := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact (T.equivFin.symm i).2
    · intro hy
      exact ⟨T.equivFin ⟨y, hy⟩, by simp [t]⟩
  have hTmax : Ideal.span (Set.range t) = maximalIdeal (O₂ ⧸ I) := by
    rw [hrange]
    exact hTspan
  let t' : Fin T.card → O₂ := fun i => (Ideal.Quotient.mk_surjective (t i)).choose
  have ht' : ∀ i, Ideal.Quotient.mk I (t' i) = t i := fun i =>
    (Ideal.Quotient.mk_surjective (t i)).choose_spec
  have hmO : maximalIdeal O₂ = I ⊔ Ideal.span (Set.range t') := by
    apply le_antisymm
    · intro y hy
      have h1 : Ideal.Quotient.mk I y ∈ maximalIdeal (O₂ ⧸ I) :=
        logBaseChangeStepsBcs1_mk_mem_max I hIm hy
      have h2 : Ideal.span (Set.range t) = (Ideal.span (Set.range t')).map (Ideal.Quotient.mk I) := by
        rw [Ideal.map_span, ← Set.range_comp]
        congr 1
        ext z
        simp [ht']
      rw [← hTmax, h2] at h1
      have h3 := Ideal.mem_comap.mpr h1
      rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker] at h3
      rwa [sup_comm] at h3
    · refine sup_le hIm ?_
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      have hti : t i ∈ maximalIdeal (O₂ ⧸ I) := by
        rw [← hTmax]
        exact Ideal.subset_span ⟨i, rfl⟩
      exact (mem_maximalIdeal _).mp hti (by rw [← ht']; exact hu.map _)
  let v : Fin T.card → D₂ := fun i => ι₂ (t' i)
  have hv : maximalIdeal D₂ = (maximalIdeal D₁).map θ ⊔ Ideal.span (Set.range v) := by
    rw [← hm₂, hmO, Ideal.map_sup, hker, Ideal.map_span, ← Set.range_comp]
    rfl
  refine ⟨T.card, v, hv, ?_⟩
  let _ : Algebra D₁ D₂ := θ.toAlgebra
  have : Module.Flat D₁ D₂ := hθf
  have hθm : (maximalIdeal D₁).map θ ≤ maximalIdeal D₂ := by
    rw [hv]
    exact le_sup_left
  have hcomap : maximalIdeal D₁ = (maximalIdeal D₂).comap θ :=
    (maximalIdeal.isMaximal D₁).eq_of_le (Ideal.IsPrime.comap θ).ne_top
      (Ideal.map_le_iff_le_comap.mp hθm)
  have hlo : (maximalIdeal D₂).LiesOver (maximalIdeal D₁) := ⟨hcomap⟩
  have h := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (maximalIdeal D₁)
    (maximalIdeal D₂)
  rw [show algebraMap D₁ D₂ = θ from rfl] at h
  set Pb := (maximalIdeal D₂).map (Ideal.Quotient.mk ((maximalIdeal D₁).map θ)) with hPb
  have hPbp : Pb.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rw [Ideal.mk_ker]; exact hθm)
  have hδ : Pb.height = (T.card : ℕ∞) := by
    apply le_antisymm
    · have hP : Pb = Ideal.span (Set.range fun i => Ideal.Quotient.mk ((maximalIdeal D₁).map θ) (v i)) := by
        rw [hPb]
        conv_lhs => rw [hv]
        rw [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_span, ← Set.range_comp]
        rfl
      calc Pb.height ≤ Pb.spanFinrank := Ideal.height_le_spanFinrank _ hPbp.ne_top
        _ ≤ T.card := by
          have h1 : Pb.spanFinrank ≤ T.card := by
            rw [hP]
            refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range _)).trans ?_
            rw [← Set.image_univ]
            exact (Set.ncard_image_le (Set.toFinite _)).trans (by simp)
          exact_mod_cast h1
    · have hk : ((T.card : ℕ) : WithBot ℕ∞) = ((maximalIdeal (O₂ ⧸ I)).height : WithBot ℕ∞) := by
        rw [hTcard, maximalIdeal_height_eq_ringKrullDim]
        exact hS.spanFinrank_maximalIdeal
      have hk' : ((T.card : ℕ) : ℕ∞) = (maximalIdeal (O₂ ⧸ I)).height := by exact_mod_cast hk
      rw [hk']
      have h2 := logBaseChangeStepsBcs1_height_le hι₂ I hIm
      rwa [hker] at h2
  rw [← maximalIdeal_height_eq_ringKrullDim, ← maximalIdeal_height_eq_ringKrullDim, h, hδ]
  norm_cast

private theorem logBaseChangeStepsBcs1_dim_sep {D₁ D₂ : Type u} [CommRing D₁] [CommRing D₂]
    [IsLocalRing D₁] [IsLocalRing D₂] [IsNoetherianRing D₁] [IsNoetherianRing D₂]
    (θ : D₁ →+* D₂) (hθf : θ.Flat) (hm : (maximalIdeal D₁).map θ = maximalIdeal D₂) :
    ringKrullDim D₂ = ringKrullDim D₁ + ((0 : ℕ) : WithBot ℕ∞) := by
  let _ : Algebra D₁ D₂ := θ.toAlgebra
  have : Module.Flat D₁ D₂ := hθf
  have hcomap : maximalIdeal D₁ = (maximalIdeal D₂).comap θ :=
    (maximalIdeal.isMaximal D₁).eq_of_le (Ideal.IsPrime.comap θ).ne_top
      (Ideal.map_le_iff_le_comap.mp hm.le)
  have hlo : (maximalIdeal D₂).LiesOver (maximalIdeal D₁) := ⟨hcomap⟩
  have h := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (maximalIdeal D₁)
    (maximalIdeal D₂)
  rw [show algebraMap D₁ D₂ = θ from rfl, hm, Ideal.map_quotient_self, Ideal.height_bot,
    add_zero] at h
  rw [← maximalIdeal_height_eq_ringKrullDim, ← maximalIdeal_height_eq_ringKrullDim, h]
  simp

theorem logBaseChangeSteps_lift_fs (g : Gauge N₀) (hg : ∀ p, p₀ ≤ p → g.Good p) (ρ : O₁ →+* O₂)
    [IsLocalHom ρ] {ι₁ : O₁ →+* D₁} (hι₁ : LocalInvariant.IsLocalCompletion ι₁)
    {ι₂ : O₂ →+* D₂} (hι₂ : LocalInvariant.IsLocalCompletion ι₂) (hflat : (ι₂.comp ρ).Flat)
    {θ : D₁ →+* D₂} (hθ : θ.comp ι₁ = ι₂.comp ρ)
    (hS : IsRegularLocalRing (O₂ ⧸ (maximalIdeal O₁).map ρ))
    {ιB : Type*} (b : ιB → O₁)
    (hb : IsPBasis (ringChar (ResidueField O₁)) (fun i => residue O₁ (b i)))
    (d : ιB → Derivation ℤ (O₂ ⧸ (maximalIdeal O₁).map ρ) (O₂ ⧸ (maximalIdeal O₁).map ρ))
    (hd : ∀ i j, d i (Ideal.Quotient.mk ((maximalIdeal O₁).map ρ) (ρ (b j))) =
      if j = i then 1 else 0)
    (e : Fin s → O₁) (hD₁ : IsLogGerm D₁ (fun j => ι₁ (e j)) p₀ N₀)
    (hD₂ : IsLogGerm D₂ (fun j => ι₂ (ρ (e j))) p₀ N₀)
    {m a f : ℕ} {x : Fin m → D₁} {Y : Fin a → D₁} {u : Fin f → D₁}
    {w : Fin a → ℚ} (hL : IsLogGermLift (e := fun j => ι₁ (e j)) g x Y u w) :
    ∃ (f' : ℕ) (u' : Fin f' → D₂), IsLogGermLift (e := fun j => ι₂ (ρ (e j))) g
      (fun i => θ (x i)) (fun j => θ (Y j)) u' w := by
  have : IsNoetherianRing D₁ := hD₁.isNoetherianRing
  have : IsNoetherianRing D₂ := hD₂.isNoetherianRing
  have hθf : θ.Flat := logBaseChangeSteps_flat ρ hι₁ hι₂ hflat hθ
  have hc := logBaseChangeSteps_inv1_fs g hg ρ hι₁ hι₂ hflat hθ hS b hb d hd e hD₁ hD₂
  have he : (fun j => ι₂ (ρ (e j))) = fun j => θ (ι₁ (e j)) := funext fun j => by
    rw [← RingHom.comp_apply ι₂ ρ, ← hθ, RingHom.comp_apply]
  rw [he] at hc ⊢
  obtain ⟨r, v, hv, hdim⟩ := logBaseChangeStepsBcs1_fibre_fs ρ hι₁ hι₂ hθ hθf hS
  exact ⟨f + r, _, logBaseChangeStepsBcs1_lift_core g θ hθf (fun j => ι₁ (e j)) hc v hv hdim hL⟩

theorem logBaseChangeSteps_lift_sep (g : Gauge N₀) (hg : ∀ p, p₀ ≤ p → g.Good p) (ρ : O₁ →+* O₂)
    [IsLocalHom ρ] {ι₁ : O₁ →+* D₁} (hι₁ : LocalInvariant.IsLocalCompletion ι₁)
    {ι₂ : O₂ →+* D₂} (hι₂ : LocalInvariant.IsLocalCompletion ι₂) (hflat : (ι₂.comp ρ).Flat)
    {θ : D₁ →+* D₂} (hθ : θ.comp ι₁ = ι₂.comp ρ)
    (hS : (maximalIdeal O₁).map ρ = maximalIdeal O₂)
    (hj : IsPSeparable (ringChar (ResidueField O₁)) (ResidueField.map ρ))
    (e : Fin s → O₁) (hD₁ : IsLogGerm D₁ (fun j => ι₁ (e j)) p₀ N₀)
    (hD₂ : IsLogGerm D₂ (fun j => ι₂ (ρ (e j))) p₀ N₀)
    {m a f : ℕ} {x : Fin m → D₁} {Y : Fin a → D₁} {u : Fin f → D₁}
    {w : Fin a → ℚ} (hL : IsLogGermLift (e := fun j => ι₁ (e j)) g x Y u w) :
    ∃ (f' : ℕ) (u' : Fin f' → D₂), IsLogGermLift (e := fun j => ι₂ (ρ (e j))) g
      (fun i => θ (x i)) (fun j => θ (Y j)) u' w := by
  have : IsNoetherianRing D₁ := hD₁.isNoetherianRing
  have : IsNoetherianRing D₂ := hD₂.isNoetherianRing
  have hθf : θ.Flat := logBaseChangeSteps_flat ρ hι₁ hι₂ hflat hθ
  have hc := logBaseChangeSteps_inv1_sep g hg ρ hι₁ hι₂ hflat hθ hS hj e hD₁ hD₂
  have he : (fun j => ι₂ (ρ (e j))) = fun j => θ (ι₁ (e j)) := funext fun j => by
    rw [← RingHom.comp_apply ι₂ ρ, ← hθ, RingHom.comp_apply]
  rw [he] at hc ⊢
  have hm₁ := LocalInvariant.baseChange_map_maximalIdeal_of_isLocalCompletion hι₁
  have hm₂ := LocalInvariant.baseChange_map_maximalIdeal_of_isLocalCompletion hι₂
  have hm : (maximalIdeal D₁).map θ = maximalIdeal D₂ := by
    rw [← hm₁, Ideal.map_map, hθ, ← Ideal.map_map, hS, hm₂]
  have hv : maximalIdeal D₂ =
      (maximalIdeal D₁).map θ ⊔ Ideal.span (Set.range (Fin.elim0 : Fin 0 → D₂)) := by
    rw [Set.range_eq_empty, Ideal.span_empty, sup_bot_eq, hm]
  exact ⟨f + 0, _, logBaseChangeStepsBcs1_lift_core g θ hθf (fun j => ι₁ (e j)) hc Fin.elim0 hv
    (logBaseChangeStepsBcs1_dim_sep θ hθf hm) hL⟩

private theorem logBaseChangeSteps_bcs2_den {a : ℕ} (w : Fin a → ℚ) (hw : ∀ j, 0 < w j) :
    ∃ N : ℕ, 0 < N ∧ ∃ nY : Fin a → ℕ, (∀ j, 0 < nY j) ∧ ∀ j, w j = (nY j : ℚ) / N := by
  refine ⟨∏ j, (w j).den, Finset.prod_pos fun j _ => (w j).den_pos, ?_⟩
  have hex : ∀ j, ∃ n : ℕ, (n : ℚ) = ((∏ k, (w k).den : ℕ) : ℚ) * w j := by
    intro j
    obtain ⟨c, hc⟩ : (w j).den ∣ ∏ k, (w k).den := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    refine ⟨c * (w j).num.toNat, ?_⟩
    have hnum : 0 ≤ (w j).num := Rat.num_nonneg.2 (hw j).le
    have h1 : (((w j).num.toNat : ℕ) : ℚ) = ((w j).num : ℚ) := by
      rw [show (((w j).num.toNat : ℕ) : ℚ) = (((w j).num.toNat : ℤ) : ℚ) by norm_cast,
        Int.toNat_of_nonneg hnum]
    have h2 : w j * (w j).den = (w j).num := Rat.mul_den_eq_num (w j)
    rw [hc, Nat.cast_mul, Nat.cast_mul, h1, ← h2]
    ring
  choose nY hnY using hex
  have hNpos : (0 : ℚ) < ((∏ k, (w k).den : ℕ) : ℚ) := by
    exact_mod_cast Finset.prod_pos fun j _ => (w j).den_pos
  refine ⟨nY, fun j => ?_, fun j => ?_⟩
  · have : (0 : ℚ) < nY j := by rw [hnY j]; exact mul_pos hNpos (hw j)
    exact_mod_cast this
  · rw [hnY j]
    field_simp

private theorem logBaseChangeSteps_bcs2_local (ρ : O₁ →+* O₂) [IsLocalHom ρ] [IsNoetherianRing D₁]
    {ι₁ : O₁ →+* D₁} (hι₁ : LocalInvariant.IsLocalCompletion ι₁)
    {ι₂ : O₂ →+* D₂} (hι₂ : LocalInvariant.IsLocalCompletion ι₂)
    {θ : D₁ →+* D₂} (hθ : θ.comp ι₁ = ι₂.comp ρ) : IsLocalHom θ := by
  have hm₁ : (maximalIdeal O₁).map ι₁ = maximalIdeal D₁ :=
    LocalInvariant.baseChange_map_maximalIdeal_of_isLocalCompletion hι₁
  have : IsLocalHom ι₂ := LocalInvariant.baseChange_isLocalHom_of_isLocalCompletion hι₂
  have hle : (maximalIdeal D₁).map θ ≤ maximalIdeal D₂ := by
    rw [← hm₁, Ideal.map_map, hθ, Ideal.map_le_iff_le_comap]
    intro r hr
    rw [Ideal.mem_comap, RingHom.comp_apply, mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact (mem_maximalIdeal r).mp hr (isUnit_of_map_unit ρ r (isUnit_of_map_unit ι₂ _ hu))
  refine ⟨fun y hy => ?_⟩
  by_contra hn
  exact (mem_maximalIdeal _).mp (hle (Ideal.mem_map_of_mem θ ((mem_maximalIdeal y).mpr hn))) hy

private theorem logBaseChangeSteps_bcs2_mu (g : Gauge N₀) (hg : ∀ p, p₀ ≤ p → g.Good p)
    (θ : D₁ →+* D₂) [IsLocalHom θ] (hθf : θ.Flat) (e : Fin s → D₁)
    (hD₁ : IsLogGerm D₁ e p₀ N₀) (hD₂ : IsLogGerm D₂ (fun j => θ (e j)) p₀ N₀)
    (hlift : ∀ (m a f : ℕ) (x : Fin m → D₁) (Y : Fin a → D₁) (u : Fin f → D₁) (w : Fin a → ℚ),
      IsLogGermLift (e := e) g x Y u w → ∃ (f' : ℕ) (u' : Fin f' → D₂),
        IsLogGermLift (e := fun j => θ (e j)) g (fun i => θ (x i)) (fun j => θ (Y j)) u' w) :
    logMu D₂ (fun j => θ (e j)) = logMu D₁ e := by
  have := hD₁.isNoetherianRing
  have := hD₂.isNoetherianRing
  have := hD₁.isReduced
  have := hD₂.isReduced
  obtain ⟨-, m, a, f, x, Y, u, w, hL⟩ := logGerm_exists_lift g (hg _ hD₁.le_residueChar) hD₁
  obtain ⟨f', u', hL'⟩ := hlift m a f x Y u w hL
  obtain ⟨M, hM⟩ := logOmega_const_mem g hD₁ hL
  set K : ℕ := ⌈max M 1⌉₊ with hKdef
  have hK : 0 < K := Nat.ceil_pos.2 (lt_of_lt_of_le one_pos (le_max_right _ _))
  have hMK : M ≤ (K : ℝ) := (le_max_left M 1).trans (Nat.le_ceil _)
  have hε := hM (K : ℝ) hMK
  obtain ⟨N, hN, nY, hnY, hwN⟩ := logBaseChangeSteps_bcs2_den w (fun j => (hL.2.2.1 j).1)
  set nE : Fin s → ℕ := fun _ => N * K with hnE
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hweights : (Fin.append (fun j => (nY j : ℝ)) fun j => (nE j : ℝ)) =
      (N : ℝ) • Fin.append (fun j => (w j : ℝ)) (fun _ : Fin s => (K : ℝ)) := by
    funext k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · simp only [Fin.append_left, Pi.smul_apply, smul_eq_mul]
      rw [hwN j]
      push_cast
      field_simp
    · simp only [Fin.append_right, Pi.smul_apply, smul_eq_mul, hnE]
      push_cast
      ring
  have hmem₁ : ∀ i, x i ∈ valuativeLevel (Fin.append Y e)
      (Fin.append (fun j => (nY j : ℝ)) fun j => (nE j : ℝ)) N := by
    intro i
    rw [hweights, valuativeLevel_smul_weights _ _ _ hNR, div_self hNR.ne']
    exact hε.2 i
  have hz : ∀ k, Fin.append Y e k ∈ maximalIdeal D₁ := by
    intro k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · rw [Fin.append_left, ← hL.1]
      exact Ideal.subset_span (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
    · rw [Fin.append_right]
      exact hD₁.mem_maximalIdeal j
  have hω : ∀ k, 0 ≤ (Fin.append (fun j => (nY j : ℝ)) fun j => (nE j : ℝ)) k := by
    intro k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · rw [Fin.append_left]; positivity
    · rw [Fin.append_right]; positivity
  have happ : (fun k => θ (Fin.append Y e k)) =
      Fin.append (fun j => θ (Y j)) (fun j => θ (e j)) := by
    funext k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · simp only [Fin.append_left]
    · simp only [Fin.append_right]
  have hmem₂ : ∀ i, θ (x i) ∈ valuativeLevel (Fin.append (fun j => θ (Y j)) fun j => θ (e j))
      (Fin.append (fun j => (nY j : ℝ)) fun j => (nE j : ℝ)) N := by
    intro i
    rw [← happ]
    exact (logBaseChangeSteps_level θ hθf (Fin.append Y e) hz _ hω _ (x i)).2 (hmem₁ i)
  have hallow₁ : (∃ j, 0 < nE j) ∨ ((ringChar (ResidueField D₁) : ℕ) : D₁) = 0 := by
    by_cases hs : 0 < s
    · exact Or.inl ⟨⟨0, hs⟩, Nat.mul_pos hN hK⟩
    · exact Or.inr (hD₁.vertical.resolve_right fun h => hs h.1)
  have hallow₂ : (∃ j, 0 < nE j) ∨ ((ringChar (ResidueField D₂) : ℕ) : D₂) = 0 := by
    by_cases hs : 0 < s
    · exact Or.inl ⟨⟨0, hs⟩, Nat.mul_pos hN hK⟩
    · exact Or.inr (hD₂.vertical.resolve_right fun h => hs h.1)
  have hc₁ : IsLogConeData (e := e) p₀ N₀ x Y u N nY nE :=
    ⟨hD₁, IsLogGermLift.isLogPreLift g hD₁ hL, hN, hnY, hmem₁, hallow₁⟩
  have hc₂ : IsLogConeData (e := fun j => θ (e j)) p₀ N₀ (fun i => θ (x i)) (fun j => θ (Y j)) u'
      N nY nE :=
    ⟨hD₂, IsLogGermLift.isLogPreLift g hD₂ hL', hN, hnY, hmem₂, hallow₂⟩
  obtain ⟨hp₁, -⟩ := logConeBase_equiv hc₁
  obtain ⟨hp₂, -⟩ := logConeBase_equiv hc₂
  have : (RingHom.ker (algebraMap D₁ (logGr x Y e N nY nE))).IsPrime := hp₁
  have : (RingHom.ker (algebraMap D₂ (logGr (fun i => θ (x i)) (fun j => θ (Y j))
      (fun j => θ (e j)) N nY nE))).IsPrime := hp₂
  have hdom₁ : IsDomain (logConeBase x Y e N nY nE) := Ideal.Quotient.isDomain _
  have hdom₂ : IsDomain (logConeBase (fun i => θ (x i)) (fun j => θ (Y j))
      (fun j => θ (e j)) N nY nE) := Ideal.Quotient.isDomain _
  have hr₁ := logCone_rank hc₁
  have hr₂ := logCone_rank hc₂
  let _ : Algebra D₁ D₂ := θ.toAlgebra
  have : Module.Flat D₁ D₂ := hθf
  have : IsLocalHom (algebraMap D₁ D₂) := ‹IsLocalHom θ›
  have : Module.FaithfullyFlat D₁ D₂ := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have : IsDomain (logConeBase (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j))
      (fun j => algebraMap D₁ D₂ (e j)) N nY nE) := hdom₂
  have hspan : Ideal.span (Set.range (fun i => algebraMap D₁ D₂ (x i)) ∪
      Set.range (fun j => algebraMap D₁ D₂ (Y j)) ∪
      {z | ∃ j, 0 < nE j ∧ z = algebraMap D₁ D₂ (e j)}) =
      (Ideal.span (Set.range x ∪ Set.range Y ∪ {z | ∃ j, 0 < nE j ∧ z = e j})).map
        (algebraMap D₁ D₂) := by
    rw [Ideal.map_span]
    congr 1
    ext z
    simp only [Set.mem_union, Set.mem_range, Set.mem_ofPred_eq, Set.image_union, Set.mem_image]
    constructor
    · rintro ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨j, hj, rfl⟩)
      · exact Or.inl (Or.inl ⟨x i, ⟨i, rfl⟩, rfl⟩)
      · exact Or.inl (Or.inr ⟨Y j, ⟨j, rfl⟩, rfl⟩)
      · exact Or.inr ⟨e j, ⟨j, hj, rfl⟩, rfl⟩
    · rintro ((⟨_, ⟨i, rfl⟩, rfl⟩ | ⟨_, ⟨j, rfl⟩, rfl⟩) | ⟨_, ⟨j, hj, rfl⟩, rfl⟩)
      · exact Or.inl (Or.inl ⟨i, rfl⟩)
      · exact Or.inl (Or.inr ⟨j, rfl⟩)
      · exact Or.inr ⟨j, hj, rfl⟩
  have hker : (logConeKer (fun i => algebraMap D₁ D₂ (x i)) (fun j => algebraMap D₁ D₂ (Y j))
      (fun j => algebraMap D₁ D₂ (e j)) N nY nE).comap (algebraMap D₁ D₂) =
      logConeKer x Y e N nY nE := by
    rw [logConeNc_ker_eq _ _ _ N nY nE hN hnY, logConeNc_ker_eq _ _ _ N nY nE hN hnY, hspan,
      Ideal.comap_map_eq_self_of_faithfullyFlat]
  have hbc := logGr_genericRank_baseChange x Y e N nY nE hker
  rw [← hr₁, ← hr₂]
  exact hbc

theorem logBaseChangeSteps_mu_fs (g : Gauge N₀) (hg : ∀ p, p₀ ≤ p → g.Good p) (ρ : O₁ →+* O₂)
    [IsLocalHom ρ] {ι₁ : O₁ →+* D₁} (hι₁ : LocalInvariant.IsLocalCompletion ι₁)
    {ι₂ : O₂ →+* D₂} (hι₂ : LocalInvariant.IsLocalCompletion ι₂) (hflat : (ι₂.comp ρ).Flat)
    {θ : D₁ →+* D₂} (hθ : θ.comp ι₁ = ι₂.comp ρ)
    (hS : IsRegularLocalRing (O₂ ⧸ (maximalIdeal O₁).map ρ))
    {ιB : Type*} (b : ιB → O₁)
    (hb : IsPBasis (ringChar (ResidueField O₁)) (fun i => residue O₁ (b i)))
    (d : ιB → Derivation ℤ (O₂ ⧸ (maximalIdeal O₁).map ρ) (O₂ ⧸ (maximalIdeal O₁).map ρ))
    (hd : ∀ i j, d i (Ideal.Quotient.mk ((maximalIdeal O₁).map ρ) (ρ (b j))) =
      if j = i then 1 else 0)
    (e : Fin s → O₁) (hD₁ : IsLogGerm D₁ (fun j => ι₁ (e j)) p₀ N₀)
    (hD₂ : IsLogGerm D₂ (fun j => ι₂ (ρ (e j))) p₀ N₀) :
    logMu D₂ (fun j => ι₂ (ρ (e j))) = logMu D₁ (fun j => ι₁ (e j)) := by
  have := hD₁.isNoetherianRing
  have := hD₂.isNoetherianRing
  have he : (fun j => ι₂ (ρ (e j))) = fun j => θ (ι₁ (e j)) :=
    funext fun j => (congrArg (fun h : O₁ →+* D₂ => h (e j)) hθ).symm
  have hθf : θ.Flat := logBaseChangeSteps_flat ρ hι₁ hι₂ hflat hθ
  have : IsLocalHom θ := logBaseChangeSteps_bcs2_local ρ hι₁ hι₂ hθ
  have hD₂' : IsLogGerm D₂ (fun j => θ (ι₁ (e j))) p₀ N₀ := by
    have h := hD₂
    rw [he] at h
    exact h
  rw [he]
  refine logBaseChangeSteps_bcs2_mu g hg θ hθf (fun j => ι₁ (e j)) hD₁ hD₂'
    fun m a f x Y u w hL => ?_
  have h := logBaseChangeSteps_lift_fs g hg ρ hι₁ hι₂ hflat hθ hS b hb d hd e hD₁ hD₂ hL
  rw [he] at h
  exact h

theorem logBaseChangeSteps_mu_sep (g : Gauge N₀) (hg : ∀ p, p₀ ≤ p → g.Good p) (ρ : O₁ →+* O₂)
    [IsLocalHom ρ] {ι₁ : O₁ →+* D₁} (hι₁ : LocalInvariant.IsLocalCompletion ι₁)
    {ι₂ : O₂ →+* D₂} (hι₂ : LocalInvariant.IsLocalCompletion ι₂) (hflat : (ι₂.comp ρ).Flat)
    {θ : D₁ →+* D₂} (hθ : θ.comp ι₁ = ι₂.comp ρ)
    (hS : (maximalIdeal O₁).map ρ = maximalIdeal O₂)
    (hj : IsPSeparable (ringChar (ResidueField O₁)) (ResidueField.map ρ))
    (e : Fin s → O₁) (hD₁ : IsLogGerm D₁ (fun j => ι₁ (e j)) p₀ N₀)
    (hD₂ : IsLogGerm D₂ (fun j => ι₂ (ρ (e j))) p₀ N₀) :
    logMu D₂ (fun j => ι₂ (ρ (e j))) = logMu D₁ (fun j => ι₁ (e j)) := by
  have := hD₁.isNoetherianRing
  have := hD₂.isNoetherianRing
  have he : (fun j => ι₂ (ρ (e j))) = fun j => θ (ι₁ (e j)) :=
    funext fun j => (congrArg (fun h : O₁ →+* D₂ => h (e j)) hθ).symm
  have hθf : θ.Flat := logBaseChangeSteps_flat ρ hι₁ hι₂ hflat hθ
  have : IsLocalHom θ := logBaseChangeSteps_bcs2_local ρ hι₁ hι₂ hθ
  have hD₂' : IsLogGerm D₂ (fun j => θ (ι₁ (e j))) p₀ N₀ := by
    have h := hD₂
    rw [he] at h
    exact h
  rw [he]
  refine logBaseChangeSteps_bcs2_mu g hg θ hθf (fun j => ι₁ (e j)) hD₁ hD₂'
    fun m a f x Y u w hL => ?_
  have h := logBaseChangeSteps_lift_sep g hg ρ hι₁ hι₂ hflat hθ hS hj e hD₁ hD₂ hL
  rw [he] at h
  exact h

private theorem logBaseChangeStepsBcs3_omega (θ : D₁ →+* D₂) [IsLocalHom θ] (hθ : θ.Flat)
    {e : Fin s → D₁} (hD₁ : IsLogGerm D₁ e p₀ N₀) (hD₂ : IsLogGerm D₂ (fun j => θ (e j)) p₀ N₀)
    {Ng : ℕ} {g : Gauge Ng} {m a f : ℕ} {x : Fin m → D₁} {Y : Fin a → D₁} {u : Fin f → D₁}
    {w : Fin a → ℚ} (hL : IsLogGermLift (e := e) g x Y u w) {ε : Fin s → ℝ}
    (hε : ε ∈ logOmega (e := e) x Y w) :
    ε ∈ logOmega (e := fun j => θ (e j)) (fun i => θ (x i)) (fun j => θ (Y j)) w := by
  have := hD₁.isNoetherianRing
  have := hD₂.isNoetherianRing
  have := hD₁.isReduced
  have := hD₂.isReduced
  have hz : ∀ k, Fin.append Y e k ∈ maximalIdeal D₁ := by
    intro k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · rw [Fin.append_left, ← hL.1]
      exact Ideal.subset_span (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
    · rw [Fin.append_right]
      exact hD₁.mem_maximalIdeal j
  have hω : ∀ k, 0 ≤ Fin.append (fun j => ((w j : ℚ) : ℝ)) ε k := by
    intro k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · rw [Fin.append_left]
      exact_mod_cast (hL.2.2.1 j).1.le
    · rw [Fin.append_right]
      exact hε.1 j
  have happ : (fun k => θ (Fin.append Y e k)) = Fin.append (fun j => θ (Y j)) (fun j => θ (e j)) := by
    funext k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k <;> simp
  refine ⟨hε.1, fun i => ?_⟩
  have h := (logBaseChangeSteps_level θ hθ (Fin.append Y e) hz _ hω 1 (x i)).mpr (hε.2 i)
  rw [happ] at h
  exact h

theorem logBaseChangeSteps_solvable_fs (g : Gauge N₀) (hg : ∀ p, p₀ ≤ p → g.Good p) (ρ : O₁ →+* O₂)
    [IsLocalHom ρ] {ι₁ : O₁ →+* D₁} (hι₁ : LocalInvariant.IsLocalCompletion ι₁)
    {ι₂ : O₂ →+* D₂} (hι₂ : LocalInvariant.IsLocalCompletion ι₂) (hflat : (ι₂.comp ρ).Flat)
    {θ : D₁ →+* D₂} (hθ : θ.comp ι₁ = ι₂.comp ρ)
    (hS : IsRegularLocalRing (O₂ ⧸ (maximalIdeal O₁).map ρ))
    {ιB : Type*} (b : ιB → O₁)
    (hb : IsPBasis (ringChar (ResidueField O₁)) (fun i => residue O₁ (b i)))
    (d : ιB → Derivation ℤ (O₂ ⧸ (maximalIdeal O₁).map ρ) (O₂ ⧸ (maximalIdeal O₁).map ρ))
    (hd : ∀ i j, d i (Ideal.Quotient.mk ((maximalIdeal O₁).map ρ) (ρ (b j))) =
      if j = i then 1 else 0)
    (e : Fin s → O₁) (hD₁ : IsLogGerm D₁ (fun j => ι₁ (e j)) p₀ N₀)
    (hD₂ : IsLogGerm D₂ (fun j => ι₂ (ρ (e j))) p₀ N₀)
    {m a f : ℕ} {x : Fin m → D₁} {Y : Fin a → D₁} {u : Fin f → D₁}
    {w : Fin a → ℚ} (hL : IsLogGermLift (e := fun j => ι₁ (e j)) g x Y u w)
    {ε : Fin s → ℝ} (hε : ε ∈ logOmega (e := fun j => ι₁ (e j)) x Y w)
    (hεpos : ∀ j, 0 < ε j)
    (hsol : IsLogSolvableAt (e := fun j => ι₂ (ρ (e j))) g (fun i => θ (x i)) (fun j => θ (Y j)) w ε) :
    IsLogSolvableAt (e := fun j => ι₁ (e j)) g x Y w ε := by
  classical
  have hθι : ∀ r, θ (ι₁ r) = ι₂ (ρ r) := fun r => RingHom.congr_fun hθ r
  obtain ⟨f', u', hL₂⟩ := logBaseChangeSteps_lift_fs g hg ρ hι₁ hι₂ hflat hθ hS b hb d hd e hD₁
    hD₂ hL
  have hc : logInv1 D₂ (fun j => ι₂ (ρ (e j))) g = logInv1 D₁ (fun j => ι₁ (e j)) g := by
    rw [← hL₂.2.2.2.1, ← hL.2.2.2.1]
  have hfam : (fun j => ι₂ (ρ (e j))) = fun j => θ (ι₁ (e j)) :=
    funext fun j => (hθι (e j)).symm
  rw [hfam] at hD₂ hsol hL₂ hc
  have := hD₁.isNoetherianRing
  have := hD₂.isNoetherianRing
  obtain ⟨N, nY, nE, hN, hwN, hεN, hdom₂, F₂, hF₂, hinv₂⟩ := hsol
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hpos : ∀ j, 0 < nE j := fun j => by
    have h := hεpos j
    rw [hεN j] at h
    exact_mod_cast (div_pos_iff_of_pos_right hN').1 h
  have hS₁ := logBaseChangeSolvable_data hD₁ hL hε hεpos hN hwN hεN
  have hθflat : θ.Flat := logBaseChangeSteps_flat ρ hι₁ hι₂ hflat hθ
  haveI : IsLocalHom θ := logBaseChangeSolvable_isLocalHom ρ hι₁ hι₂ hθ
  have hε₂ := logBaseChangeStepsBcs3_omega θ hθflat hD₁ hD₂ hL hε
  have hS₂ := logBaseChangeSolvable_data hD₂ hL₂ hε₂ hεpos hN hwN hεN
  haveI : (logConeKer x Y (fun j => ι₁ (e j)) N nY nE).IsPrime := (logConeBase_equiv hS₁).1
  haveI : IsDomain (logConeBase x Y (fun j => ι₁ (e j)) N nY nE) :=
    Ideal.Quotient.isDomain (logConeKer x Y (fun j => ι₁ (e j)) N nY nE)
  haveI := hdom₂
  obtain ⟨F₁, hF₁, -⟩ := logCone_exists_system hS₁
  obtain ⟨θA, -, hθA, hcone⟩ := logBaseChangeSolvable_coneSystem' θ hθflat hS₁ hS₂ hF₁
  have hF₂eq := logBaseChangeSolvable_coneSystem_unique hcone hF₂
  have hle := logBaseChangeSolvable_inv_fs g hg ρ hι₁ hι₂ hflat hθ hS b hb d hd hS₁ hS₂ hpos θA
    hθA F₁
  refine ⟨N, nY, nE, hN, hwN, hεN, inferInstance, F₁, hF₁, ?_⟩
  calc logSystemInv g (F₁.map MvPolynomial.coeToMvPowerSeries.ringHom)
      ≤ logSystemInv g ((F₁.map (MvPolynomial.map θA)).map
          MvPolynomial.coeToMvPowerSeries.ringHom) := hle
    _ = logSystemInv g (F₂.map MvPolynomial.coeToMvPowerSeries.ringHom) := by rw [hF₂eq]
    _ ≤ _ := hinv₂
    _ = _ := hc

theorem logBaseChangeSteps_solvable_sep (g : Gauge N₀) (hg : ∀ p, p₀ ≤ p → g.Good p) (ρ : O₁ →+* O₂)
    [IsLocalHom ρ] {ι₁ : O₁ →+* D₁} (hι₁ : LocalInvariant.IsLocalCompletion ι₁)
    {ι₂ : O₂ →+* D₂} (hι₂ : LocalInvariant.IsLocalCompletion ι₂) (hflat : (ι₂.comp ρ).Flat)
    {θ : D₁ →+* D₂} (hθ : θ.comp ι₁ = ι₂.comp ρ)
    (hS : (maximalIdeal O₁).map ρ = maximalIdeal O₂)
    (hj : IsPSeparable (ringChar (ResidueField O₁)) (ResidueField.map ρ))
    (e : Fin s → O₁) (hD₁ : IsLogGerm D₁ (fun j => ι₁ (e j)) p₀ N₀)
    (hD₂ : IsLogGerm D₂ (fun j => ι₂ (ρ (e j))) p₀ N₀)
    {m a f : ℕ} {x : Fin m → D₁} {Y : Fin a → D₁} {u : Fin f → D₁}
    {w : Fin a → ℚ} (hL : IsLogGermLift (e := fun j => ι₁ (e j)) g x Y u w)
    {ε : Fin s → ℝ} (hε : ε ∈ logOmega (e := fun j => ι₁ (e j)) x Y w)
    (hεpos : ∀ j, 0 < ε j)
    (hsol : IsLogSolvableAt (e := fun j => ι₂ (ρ (e j))) g (fun i => θ (x i)) (fun j => θ (Y j)) w ε) :
    IsLogSolvableAt (e := fun j => ι₁ (e j)) g x Y w ε := by
  classical
  have hθι : ∀ r, θ (ι₁ r) = ι₂ (ρ r) := fun r => RingHom.congr_fun hθ r
  obtain ⟨f', u', hL₂⟩ := logBaseChangeSteps_lift_sep g hg ρ hι₁ hι₂ hflat hθ hS hj e hD₁
    hD₂ hL
  have hc : logInv1 D₂ (fun j => ι₂ (ρ (e j))) g = logInv1 D₁ (fun j => ι₁ (e j)) g := by
    rw [← hL₂.2.2.2.1, ← hL.2.2.2.1]
  have hfam : (fun j => ι₂ (ρ (e j))) = fun j => θ (ι₁ (e j)) :=
    funext fun j => (hθι (e j)).symm
  rw [hfam] at hD₂ hsol hL₂ hc
  have := hD₁.isNoetherianRing
  have := hD₂.isNoetherianRing
  obtain ⟨N, nY, nE, hN, hwN, hεN, hdom₂, F₂, hF₂, hinv₂⟩ := hsol
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hpos : ∀ j, 0 < nE j := fun j => by
    have h := hεpos j
    rw [hεN j] at h
    exact_mod_cast (div_pos_iff_of_pos_right hN').1 h
  have hS₁ := logBaseChangeSolvable_data hD₁ hL hε hεpos hN hwN hεN
  have hθflat : θ.Flat := logBaseChangeSteps_flat ρ hι₁ hι₂ hflat hθ
  haveI : IsLocalHom θ := logBaseChangeSolvable_isLocalHom ρ hι₁ hι₂ hθ
  have hε₂ := logBaseChangeStepsBcs3_omega θ hθflat hD₁ hD₂ hL hε
  have hS₂ := logBaseChangeSolvable_data hD₂ hL₂ hε₂ hεpos hN hwN hεN
  haveI : (logConeKer x Y (fun j => ι₁ (e j)) N nY nE).IsPrime := (logConeBase_equiv hS₁).1
  haveI : IsDomain (logConeBase x Y (fun j => ι₁ (e j)) N nY nE) :=
    Ideal.Quotient.isDomain (logConeKer x Y (fun j => ι₁ (e j)) N nY nE)
  haveI := hdom₂
  obtain ⟨F₁, hF₁, -⟩ := logCone_exists_system hS₁
  obtain ⟨θA, -, hθA, hcone⟩ := logBaseChangeSolvable_coneSystem' θ hθflat hS₁ hS₂ hF₁
  have hF₂eq := logBaseChangeSolvable_coneSystem_unique hcone hF₂
  have hle := logBaseChangeSolvable_inv_sep g hg ρ hι₁ hι₂ hflat hθ hS hj hS₁ hS₂ hpos θA
    hθA F₁
  refine ⟨N, nY, nE, hN, hwN, hεN, inferInstance, F₁, hF₁, ?_⟩
  calc logSystemInv g (F₁.map MvPolynomial.coeToMvPowerSeries.ringHom)
      ≤ logSystemInv g ((F₁.map (MvPolynomial.map θA)).map
          MvPolynomial.coeToMvPowerSeries.ringHom) := hle
    _ = logSystemInv g (F₂.map MvPolynomial.coeToMvPowerSeries.ringHom) := by rw [hF₂eq]
    _ ≤ _ := hinv₂
    _ = _ := hc

end Steps

end LargeCharacteristic.Mixed

end
