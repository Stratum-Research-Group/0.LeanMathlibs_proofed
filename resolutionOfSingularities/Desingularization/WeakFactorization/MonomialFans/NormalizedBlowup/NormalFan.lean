import Desingularization.WeakFactorization.MonomialFans.NormalizedBlowup.MinimalFaces
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialFans.NormalizedBlowup
open Desingularization.WeakFactorization

variable {m : ℕ}

noncomputable def NewtonData.cones (F : NewtonData m) : Finset (Finset (Fin m → ℤ)) := by
  classical
  exact F.strata.biUnion (fun S => ((F.exponents S).filter (fun g => IsPointedAt S (F.exponents S) g)).biUnion
    (fun g => (F.vertexRays S g).powerset))

theorem NewtonData.mem_cones (F : NewtonData m) (τ : Finset (Fin m → ℤ)) :
    τ ∈ F.cones ↔ ∃ S ∈ F.strata, ∃ g ∈ F.exponents S, IsPointedAt S (F.exponents S) g ∧ τ ⊆ F.vertexRays S g := by
  classical
  unfold NewtonData.cones
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨S, hS, g, ⟨hg, hp⟩, hτ⟩
    exact ⟨S, hS, g, hg, hp, hτ⟩
  · rintro ⟨S, hS, g, hg, hp, hτ⟩
    exact ⟨S, hS, g, ⟨hg, hp⟩, hτ⟩

theorem NewtonData.mem_cones_iff_isNewtonVertex (F : NewtonData m) (τ : Finset (Fin m → ℤ)) :
    τ ∈ F.cones ↔ ∃ S g, IsNewtonVertex F S g ∧ τ ⊆ F.vertexRays S g := by
  rw [F.mem_cones τ]
  constructor
  · rintro ⟨S, hS, g, hg, hp, hτ⟩
    exact ⟨S, g, (And.intro hS ⟨hg, hp⟩ : IsNewtonVertex F S g), hτ⟩
  · rintro ⟨S, g, ⟨hS, hg, hp⟩, hτ⟩
    exact ⟨S, hS, g, hg, hp, hτ⟩

theorem exists_basis_of_isUnimodularVertex {S : Finset (Fin m)} {Γ : Finset (Fin m → ℤ)} {g : Fin m → ℤ} {r u : Fin m → Fin m → ℤ}
    (hF : IsUnimodularVertex S Γ g r u) : ∃ b : Module.Basis (Fin m) ℤ (Fin m → ℤ), ((S.image r : Finset _) : Set (Fin m → ℤ)) ⊆ Set.range b := by
  classical
  let f : (Fin m → ℤ) →ₗ[ℤ] (Fin m → ℤ) :=
    { toFun := fun y l => if l ∈ S then intPairing (u l) y else y l
      map_add' := by
        intro y y'
        funext l
        by_cases hl : l ∈ S <;> simp [hl, intPairing_add_right]
      map_smul' := by
        intro a y
        funext l
        show (if l ∈ S then intPairing (u l) (a • y) else (a • y) l) =
          a • (if l ∈ S then intPairing (u l) y else y l)
        by_cases hl : l ∈ S
        · rw [if_pos hl, if_pos hl, intPairing_smul_right, smul_eq_mul]
        · rw [if_neg hl, if_neg hl]
          rfl }
  have hf : ∀ y l, f y l = if l ∈ S then intPairing (u l) y else y l := fun _ _ => rfl
  let g : (Fin m → ℤ) →ₗ[ℤ] (Fin m → ℤ) :=
    { toFun := fun c => (∑ j ∈ S, c j • r j) + fun k => if k ∈ S then 0 else c k
      map_add' := by
        intro c c'
        funext k
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add_mul,
          Finset.sum_add_distrib]
        split_ifs <;> ring
      map_smul' := by
        intro a c
        funext k
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          mul_assoc, ← Finset.mul_sum]
        split_ifs <;> ring }
  have hg : ∀ c, g c = (∑ j ∈ S, c j • r j) + fun k => if k ∈ S then 0 else c k := fun _ => rfl
  have hsum : ∀ (c : Fin m → ℤ) (k : Fin m), k ∉ S → (∑ j ∈ S, c j • r j) k = 0 := by
    intro c k hk
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun j hj => by simp [hF.ray_supportedIn j hj k hk]
  have hz : ∀ (c : Fin m → ℤ) (l : Fin m), l ∈ S →
      intPairing (u l) (fun k => if k ∈ S then 0 else c k) = 0 := by
    intro c l hl
    unfold intPairing
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k ∈ S
    · simp [hk]
    · simp [hk, hF.dualRay_supportedIn l hl k hk]
  have h1 : f.comp g = LinearMap.id := by
    apply LinearMap.ext
    intro c
    funext l
    rw [LinearMap.comp_apply, hf, LinearMap.id_apply]
    by_cases hl : l ∈ S
    · rw [if_pos hl, hg, intPairing_add_right, hz c l hl, add_zero, intPairing_sum_right]
      have hterm : ∀ j ∈ S, intPairing (u l) (c j • r j) = if l = j then c j else 0 := by
        intro j hj
        rw [intPairing_smul_right, hF.dual_pairing l hl j hj]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq, if_pos hl]
    · rw [if_neg hl, hg, Pi.add_apply, hsum c l hl]
      simp [hl]
  have hproj : ∀ (y : Fin m → ℤ) (k : Fin m),
      (∑ j ∈ S, intPairing (u j) y • r j) k = if k ∈ S then y k else 0 := by
    intro y k
    let yS : Fin m → ℤ := fun k => if k ∈ S then y k else 0
    have hyS : SupportedIn S yS := fun i hi => by simp [yS, hi]
    have hpair : ∀ j ∈ S, intPairing (u j) y • r j = intPairing (u j) yS • r j := by
      intro j hj
      congr 1
      unfold intPairing
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ S
      · simp [yS, hi]
      · simp [yS, hi, hF.dualRay_supportedIn j hj i hi]
    rw [Finset.sum_congr rfl hpair]
    have key := congrFun (hF.eq_sum_intPairing_smul yS hyS) k
    rw [← key]
  have h2 : g.comp f = LinearMap.id := by
    apply LinearMap.ext
    intro y
    funext k
    rw [LinearMap.comp_apply, hg, LinearMap.id_apply]
    have hfy : ∀ j ∈ S, f y j • r j = intPairing (u j) y • r j := by
      intro j hj
      rw [hf, if_pos hj]
    rw [Finset.sum_congr rfl hfy, Pi.add_apply, hproj y k, hf]
    by_cases hk : k ∈ S
    · simp [hk]
    · simp [hk]
  let e : (Fin m → ℤ) ≃ₗ[ℤ] (Fin m → ℤ) := LinearEquiv.ofLinearMap f g h1 h2
  refine ⟨Module.Basis.ofEquivFun e, ?_⟩
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
  refine ⟨i, ?_⟩
  rw [Module.Basis.coe_ofEquivFun]
  show g (Pi.single i 1) = r i
  rw [hg]
  funext k
  rw [Pi.add_apply, Finset.sum_apply,
    Finset.sum_eq_single i (fun j _ hji => by simp [Pi.single_apply, hji]) (fun h => absurd hi h)]
  by_cases hk : k ∈ S
  · simp [hk]
  · have hki : k ≠ i := fun h => hk (h ▸ hi)
    simp [hk, hki]

theorem exists_newtonVertex_of_mem_cone (F : NewtonData m) {S : Finset (Fin m)} (hS : S ∈ F.strata) {x : Fin m → ℚ}
    (hx : x ∈ rationalCone (unitVectors S)) : ∃ g, IsNewtonVertex F S g ∧ x ∈ rationalCone (F.vertexRays S g) := by
  classical
  obtain ⟨hx0, hxS⟩ := (mem_cone_unitVectors S x).1 hx
  let P : AddSubmonoid (Fin m → ℤ) :=
    { carrier := {c | 0 < pairing c x ∨ (pairing c x = 0 ∧ (c = 0 ∨ LexPositive c))}
      zero_mem' := by
        show 0 < pairing 0 x ∨ (pairing 0 x = 0 ∧ ((0 : Fin m → ℤ) = 0 ∨ LexPositive 0))
        right
        refine ⟨?_, Or.inl rfl⟩
        simp [pairing]
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [pairing_add_left]
        rcases ha with ha | ⟨ha0, ha⟩ <;> rcases hb with hb | ⟨hb0, hb⟩
        · left; linarith
        · left; linarith
        · left; linarith
        · right; exact ⟨by linarith, lexPositive_add ha hb⟩ }
  have hP : ∀ c, c ∈ P ↔ (0 < pairing c x ∨ (pairing c x = 0 ∧ (c = 0 ∨ LexPositive c))) :=
    fun c => Iff.rfl
  have htot : ∀ c : Fin m → ℤ, c ∈ P ∨ -c ∈ P := by
    intro c
    rw [hP, hP, pairing_neg_left]
    rcases lt_trichotomy (pairing c x) 0 with h | h | h
    · right; left; linarith
    · by_cases hc : c = 0
      · left; right; exact ⟨h, Or.inl hc⟩
      · rcases lexPositive_total hc with h1 | h1
        · left; right; exact ⟨h, Or.inr (by simpa using h1)⟩
        · right; right; exact ⟨by rw [h]; simp, Or.inr (by simpa using h1)⟩
    · left; left; exact h
  have hsat : ∀ c : Fin m → ℤ, ∀ n : ℕ, 0 < n → n • c ∈ P → c ∈ P := by
    intro c n hn hc
    rw [hP] at hc ⊢
    rw [pairing_nsmul_left] at hc
    have hn' : (0 : ℚ) < n := by exact_mod_cast hn
    rcases hc with hc | ⟨hc0, hc⟩
    · left; exact pos_of_mul_pos_right hc hn'.le
    · have h0 : pairing c x = 0 := by
        rcases mul_eq_zero.1 hc0 with h | h
        · exact absurd h hn'.ne'
        · exact h
      right
      refine ⟨h0, ?_⟩
      have hcomp : ∀ i, (n • c) i = 0 → c i = 0 := by
        intro i hi
        simp only [Pi.smul_apply, nsmul_eq_mul] at hi
        rcases mul_eq_zero.1 hi with h | h
        · exfalso; omega
        · exact h
      rcases hc with hc | hc
      · left; funext i; exact hcomp i (congrFun hc i)
      · right
        obtain ⟨i, hi, hj⟩ := hc
        refine ⟨i, ?_, fun j hj' => hcomp j (hj j hj')⟩
        simp only [Pi.smul_apply, nsmul_eq_mul] at hi
        exact pos_of_mul_pos_right hi (by positivity)
  have he : ∀ i ∈ S, (Pi.single i 1 : Fin m → ℤ) ∈ P := by
    intro i _
    rw [hP, pairing_single]
    rcases (hx0 i).lt_or_eq with h | h
    · left; exact h
    · right
      refine ⟨h.symm, Or.inr ⟨i, by simp, fun j hj => by simp [Pi.single_apply, hj.ne]⟩⟩
  obtain ⟨g, hg, hmin, hpt⟩ :=
    exists_pointed_vertex S (F.exponents S) (F.exponents_nonempty S hS) P htot hsat he
  have hF := F.isUnimodularVertex S hS g hg hpt
  refine ⟨g, (And.intro hS ⟨hg, hpt⟩ : IsNewtonVertex F S g), ?_⟩
  have hΓ : ∀ γ ∈ F.exponents S, SupportedIn S γ :=
    fun γ hγ => (F.exponents_supportedIn_nonneg S hS γ hγ).1
  show x ∈ rationalCone (S.image (F.ray S g))
  rw [hF.mem_cone_rays_iff hΓ (hΓ g hg)]
  refine ⟨hx0, hxS, fun γ hγ => ?_⟩
  have h1 := (hP _).1 (hmin γ hγ)
  rw [pairing_sub_left] at h1
  rcases h1 with h1 | ⟨h1, _⟩ <;> linarith

theorem cone_vertexRays_subset {F : NewtonData m} {S : Finset (Fin m)} {g : Fin m → ℤ} (h : IsNewtonVertex F S g) :
    rationalCone (F.vertexRays S g) ⊆ rationalCone (unitVectors S) := by
  intro w hw
  obtain ⟨h0, hS, _⟩ := (h.mem_cone_iff w).1 hw
  exact (mem_cone_unitVectors S w).2 ⟨h0, hS⟩

theorem card_le_of_biorthogonal (A T : Finset (Fin m)) (r u : Fin m → Fin m → ℤ) (hr : ∀ j ∈ A, ∀ l, l ∉ T → r j l = 0)
    (hd : ∀ i ∈ A, ∀ j ∈ A, intPairing (u i) (r j) = if i = j then 1 else 0) : A.card ≤ T.card := by
  classical
  have hd' : ∀ i ∈ A, ∀ j ∈ A, ∑ l : T, u i l * r j l = if i = j then 1 else 0 := by
    intro i hi j hj
    rw [← hd i hi j hj]
    unfold intPairing
    rw [Finset.sum_coe_sort T (fun l => u i l * r j l)]
    apply Finset.sum_subset (Finset.subset_univ T)
    intro l _ hl
    simp [hr j hj l hl]
  have hli : LinearIndependent ℤ (fun j : A => fun l : T => r j l) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h1 := congrArg (fun w : T → ℤ => ∑ l : T, u i l * w l) hc
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, Finset.mul_sum] at h1
    rw [Finset.sum_comm] at h1
    have hj : ∀ j : A, ∑ l : T, u i l * (c j * r j l) = if i = j then c j else 0 := by
      intro j
      have := hd' i i.2 j j.2
      rw [show (∑ l : T, u i l * (c j * r j l)) = c j * ∑ l : T, u i l * r j l by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring, this]
      by_cases hij : i = j
      · subst hij; simp
      · rw [if_neg (fun h => hij (Subtype.ext h)), if_neg hij, mul_zero]
    rw [Finset.sum_congr rfl fun j _ => hj j] at h1
    simpa using h1
  have := hli.fintype_card_le_finrank
  simpa [Module.finrank_fintype_fun_eq_card] using this

private theorem normalFan_cone_inter (F : NewtonData m) {σ τ : Finset (Fin m → ℤ)}
    (hσ : σ ∈ F.cones) (hτ : τ ∈ F.cones) :
    rationalCone σ ∩ rationalCone τ = rationalCone (σ ∩ τ) := by
  obtain ⟨S, g, h, hσ'⟩ := (F.mem_cones_iff_isNewtonVertex σ).1 hσ
  obtain ⟨S', g', h', hτ'⟩ := (F.mem_cones_iff_isNewtonVertex τ).1 hτ
  apply Set.Subset.antisymm
  · rintro v ⟨hv, hv'⟩
    have hvb := cone_mono hσ' hv
    have hvb' := cone_mono hτ' hv'
    have e := minimalFace_eq h h' hvb hvb'
    have s1 := minimalFace_subset_of_mem_cone h hσ' hv
    have s2 := minimalFace_subset_of_mem_cone h' hτ' hv'
    rw [← e] at s2
    exact cone_mono (Finset.subset_inter s1 s2) (mem_cone_minimalFace h hvb)
  · exact Set.subset_inter (cone_mono Finset.inter_subset_left) (cone_mono Finset.inter_subset_right)

private theorem normalFan_sum_mem_cone (τ : Finset (Fin m → ℤ)) :
    (∑ a ∈ τ, toRat a) ∈ rationalCone τ := by
  unfold rationalCone
  refine ⟨fun _ => 1, fun _ => zero_le_one, ?_⟩
  simp only [one_smul]
  rfl

private theorem normalFan_subset_vertexRays {F : NewtonData m} {S' S : Finset (Fin m)} {g' : Fin m → ℤ}
    {τ : Finset (Fin m → ℤ)} (h' : IsNewtonVertex F S' g') (hτ : τ ⊆ F.vertexRays S' g')
    (hS : S ∈ F.strata) (hsub : rationalCone τ ⊆ rationalCone (unitVectors S)) :
    ∃ g, IsNewtonVertex F S g ∧ τ ⊆ F.vertexRays S g := by
  classical
  have hτ2 : τ ⊆ S'.image (F.ray S' g') := hτ
  have hv : (∑ a ∈ τ, toRat a) ∈ rationalCone τ := normalFan_sum_mem_cone τ
  obtain ⟨g, hg, hvg⟩ := exists_newtonVertex_of_mem_cone F hS (hsub hv)
  refine ⟨g, hg, ?_⟩
  have hvb' := cone_mono hτ hv
  have e := minimalFace_eq h' hg hvb' hvg
  have hF := h'.isUnimodularVertex
  intro a ha
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (hτ2 ha)
  have hpos : 0 < pairing (F.dualRay S' g' i) (∑ a ∈ τ, toRat a) := by
    rw [pairing_sum]
    have hb : ∀ b ∈ τ, pairing (F.dualRay S' g' i) (toRat b) =
        if b = F.ray S' g' i then 1 else 0 := by
      intro b hb
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (hτ2 hb)
      rw [hF.pairing_dualRay_ray hi hj]
      by_cases hij : i = j
      · subst hij
        simp
      · rw [if_neg hij, if_neg]
        intro hr
        exact hij (hF.ray_injective hi hj hr.symm)
    rw [Finset.sum_congr rfl hb]
    simp [ha]
  have hmem := (ray_mem_minimalFace_iff h' _ hi).2 hpos
  rw [e] at hmem
  exact minimalFace_subset_vertexRays F S g _ hmem

theorem exists_normalFan (F : NewtonData m) : ∃ Δ : RegularFan m,
    (∀ τ, τ ∈ Δ.cones ↔ ∃ S ∈ F.strata, ∃ g ∈ F.exponents S, IsPointedAt S (F.exponents S) g ∧ τ ⊆ F.vertexRays S g) ∧
    (∀ Δ₀ : RegularFan m, Δ₀.cones = F.strata.image unitVectors → Δ.IsRefinement Δ₀ ∧ Δ.IsProjectiveOver Δ₀) ∧
    (∀ τ ∈ Δ.cones, ∀ S ∈ F.strata, rationalCone τ ⊆ rationalCone (unitVectors S) →
      ∃ g ∈ F.exponents S, IsPointedAt S (F.exponents S) g ∧ τ ⊆ F.vertexRays S g) := by
  classical
  have hdown : ∀ σ ∈ F.cones, ∀ τ ⊆ σ, τ ∈ F.cones := by
    intro σ hσ τ hτσ
    obtain ⟨S, hS, g, hg, hp, hσ'⟩ := (F.mem_cones σ).1 hσ
    exact (F.mem_cones τ).2 ⟨S, hS, g, hg, hp, hτσ.trans hσ'⟩
  have hbasis : ∀ σ ∈ F.cones, ∃ b : Module.Basis (Fin m) ℤ (Fin m → ℤ),
      (σ : Set (Fin m → ℤ)) ⊆ Set.range b := by
    intro σ hσ
    obtain ⟨S, g, h, hσ'⟩ := (F.mem_cones_iff_isNewtonVertex σ).1 hσ
    obtain ⟨b, hb⟩ := exists_basis_of_isUnimodularVertex h.isUnimodularVertex
    exact ⟨b, fun x hx => hb (Finset.mem_coe.2 (hσ' (Finset.mem_coe.1 hx)))⟩
  let Δ : RegularFan m :=
    RegularFan.mk F.cones hdown hbasis (fun σ hσ τ hτ => normalFan_cone_inter F hσ hτ)
  refine ⟨Δ, fun τ => F.mem_cones τ, ?_, ?_⟩
  · intro Δ₀ hΔ₀
    have hsupp_sub : ∀ σ ∈ F.cones, ∃ σ₀ ∈ Δ₀.cones, rationalCone σ ⊆ rationalCone σ₀ := by
      intro σ hσ
      obtain ⟨S, g, h, hσ'⟩ := (F.mem_cones_iff_isNewtonVertex σ).1 hσ
      have hS : S ∈ F.strata := by
        obtain ⟨hS, _, _⟩ := h
        exact hS
      refine ⟨unitVectors S, ?_, (cone_mono hσ').trans (cone_vertexRays_subset h)⟩
      rw [hΔ₀]
      exact Finset.mem_image_of_mem _ hS
    constructor
    · unfold RegularFan.IsRefinement
      refine ⟨?_, hsupp_sub⟩
      unfold RegularFan.support
      apply Set.Subset.antisymm
      · intro x hx
        simp only [Set.mem_iUnion] at hx ⊢
        obtain ⟨σ, hσ, hxσ⟩ := hx
        obtain ⟨σ₀, hσ₀, hsub⟩ := hsupp_sub σ hσ
        exact ⟨σ₀, hσ₀, hsub hxσ⟩
      · intro x hx
        simp only [Set.mem_iUnion] at hx ⊢
        obtain ⟨σ₀, hσ₀, hxσ₀⟩ := hx
        rw [hΔ₀] at hσ₀
        obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hσ₀
        obtain ⟨g, hg, hxg⟩ := exists_newtonVertex_of_mem_cone F hS hxσ₀
        exact ⟨F.vertexRays S g, (F.mem_cones_iff_isNewtonVertex _).2 ⟨S, g, hg, subset_rfl⟩, hxg⟩
    · unfold RegularFan.IsProjectiveOver
      refine ⟨fun x => supportFunction (F.exponents (Finset.univ.filter (fun i => x i ≠ 0))) x, ?_⟩
      intro σ₀ hσ₀ σ hσ hsub hcard
      rw [hΔ₀] at hσ₀
      obtain ⟨S₀, hS₀, rfl⟩ := Finset.mem_image.1 hσ₀
      obtain ⟨S, g, h, hσ'⟩ := (F.mem_cones_iff_isNewtonVertex σ).1 hσ
      obtain ⟨g₀, h₀, hσ₀'⟩ := normalFan_subset_vertexRays h hσ' hS₀ hsub
      have hσeq : σ = F.vertexRays S₀ g₀ := by
        apply Finset.eq_of_subset_of_card_le hσ₀'
        rw [hcard, unitVectors,
          Finset.card_image_of_injective _ (fun i j hij => single_one_injective hij)]
        exact (Finset.card_image_le : (S₀.image (F.ray S₀ g₀)).card ≤ S₀.card)
      subst hσeq
      let ℓ : (Fin m → ℚ) →ₗ[ℚ] ℚ :=
        { toFun := pairing g₀
          map_add' := pairing_add g₀
          map_smul' := fun a w => by
            simp only [RingHom.id_apply, smul_eq_mul]
            exact pairing_smul g₀ a w }
      refine ⟨ℓ, fun x hx => ?_⟩
      obtain ⟨hx0, hxS⟩ := (mem_cone_unitVectors S₀ x).1 hx
      have hψ : supportFunction (F.exponents (Finset.univ.filter (fun i => x i ≠ 0))) x =
          supportFunction (F.exponents S₀) x := by
        have hT : Finset.univ.filter (fun i => x i ≠ 0) ⊆ S₀ := by
          intro i hi
          by_contra hiS
          exact (Finset.mem_filter.1 hi).2 (hxS i hiS)
        refine (F.supportFunction_compat S₀ hS₀ _ hT x hx0 ?_).symm
        intro i hi
        by_contra hne
        exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩)
      have hg₀ : g₀ ∈ F.exponents S₀ := by
        obtain ⟨_, hg₀, _⟩ := h₀
        exact hg₀
      show supportFunction _ x ≤ pairing g₀ x ∧
        (supportFunction _ x = pairing g₀ x ↔ x ∈ rationalCone (F.vertexRays S₀ g₀))
      rw [hψ, h₀.mem_cone_iff x]
      refine ⟨supportFunction_le hg₀ x, ?_⟩
      constructor
      · intro he
        exact ⟨hx0, hxS, he.symm⟩
      · rintro ⟨_, _, he⟩
        exact he.symm
  · intro τ hτ S hS hsub
    obtain ⟨S', g', h', hτ'⟩ := (F.mem_cones_iff_isNewtonVertex τ).1 hτ
    obtain ⟨g, hg, hτg⟩ := normalFan_subset_vertexRays h' hτ' hS hsub
    obtain ⟨_, hg1, hg2⟩ := hg
    exact ⟨g, hg1, hg2, hτg⟩

end Desingularization.WeakFactorization.MonomialFans.NormalizedBlowup
