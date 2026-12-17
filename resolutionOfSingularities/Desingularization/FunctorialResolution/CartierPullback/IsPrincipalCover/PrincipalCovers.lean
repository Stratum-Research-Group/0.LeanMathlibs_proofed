import Desingularization.FunctorialResolution.Composition.DensityUnderComposition
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

namespace Desingularization.FunctorialResolution.CartierPullback

variable {W : Scheme.{u}}

noncomputable abbrev restrict {U V : W.Opens} (h : V ≤ U) : Γ(W, U) →+* Γ(W, V) :=
  (W.presheaf.map (homOfLE h).op).hom

theorem germ_restrict {U V : W.Opens} (h : V ≤ U) (w : W) (hw : w ∈ V) (s : Γ(W, U)) :
    W.presheaf.germ V w hw (restrict h s) = W.presheaf.germ U w (h hw) s := by
  exact W.presheaf.germ_res_apply (homOfLE h) w hw s

theorem restrict_restrict {U V V' : W.Opens} (h : V ≤ U) (h' : V' ≤ V) (s : Γ(W, U)) :
    restrict h' (restrict h s) = restrict (h'.trans h) s := by
  change (W.presheaf.map (homOfLE h).op ≫ W.presheaf.map (homOfLE h').op).hom s = _
  rw [← Functor.map_comp]
  rfl

theorem ext_of_germ {V : W.Opens} (s t : Γ(W, V))
    (h : ∀ w (hw : w ∈ V), W.presheaf.germ V w hw s = W.presheaf.germ V w hw t) : s = t := by
  exact TopCat.Presheaf.section_ext W.sheaf V s t h

theorem germ_mem_nonZeroDivisors {V : W.Opens} (hV : IsAffineOpen V) {e : Γ(W, V)} (he : e ∈ nonZeroDivisors Γ(W, V))
    (w : W) (hw : w ∈ V) : W.presheaf.germ V w hw e ∈ nonZeroDivisors (W.presheaf.stalk w) := by
  let _ : Algebra Γ(W, V) (W.presheaf.stalk w) := (W.presheaf.germ V w hw).hom.toAlgebra
  have _ : IsLocalization.AtPrime (W.presheaf.stalk w) (hV.primeIdealOf ⟨w, hw⟩).asIdeal :=
    hV.isLocalization_stalk ⟨w, hw⟩
  have halg : ∀ r, algebraMap Γ(W, V) (W.presheaf.stalk w) r = W.presheaf.germ V w hw r := fun _ => rfl
  have key : ∀ z : W.presheaf.stalk w, z * W.presheaf.germ V w hw e = 0 → z = 0 := by
    intro z hz
    obtain ⟨⟨y, m⟩, rfl⟩ := IsLocalization.mk'_surjective (hV.primeIdealOf ⟨w, hw⟩).asIdeal.primeCompl z
    rw [← halg, mul_comm, IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_eq_zero_iff] at hz
    obtain ⟨c, hc⟩ := hz
    have hcy : (c : Γ(W, V)) * y = 0 :=
      (mem_nonZeroDivisors_iff.mp he).1 _ (by rw [mul_left_comm, hc])
    exact (IsLocalization.mk'_eq_zero_iff y m).mpr ⟨c, hcy⟩
  exact mem_nonZeroDivisors_iff.mpr ⟨fun z hz => key z (by rw [mul_comm]; exact hz), key⟩

theorem ideal_pow_mul (L J : W.IdealSheafData) (n : ℕ) (V : W.affineOpens) :
    (L ^ n * J).ideal V = L.ideal V ^ n * J.ideal V := by
  rw [Scheme.IdealSheafData.ideal_mul, Scheme.IdealSheafData.ideal_pow]
  rfl

structure IsPrincipalCover (P : W.Opens) {R : Type u} [CommRing R] (ψ : R →+* Γ(W, P)) (IA : Ideal R)
    (G : Finset R) (O : R → W.Opens) : Prop where
  mem_ideal : ∀ a ∈ G, a ∈ IA
  isAffineOpen : ∀ a ∈ G, IsAffineOpen (O a)
  le : ∀ a ∈ G, O a ≤ P
  covers : ∀ w ∈ P, ∃ a ∈ G, w ∈ O a
  mem_nonZeroDivisors : ∀ a (ha : a ∈ G), restrict (le a ha) (ψ a) ∈ nonZeroDivisors Γ(W, O a)
  dvd : ∀ a (ha : a ∈ G), ∀ c ∈ IA, ∃ g, restrict (le a ha) (ψ c) = g * restrict (le a ha) (ψ a)
  basicOpen_le : ∀ a (ha : a ∈ G) b (hb : b ∈ G) (g : Γ(W, O b)),
    restrict (le b hb) (ψ a) = g * restrict (le b hb) (ψ b) → W.basicOpen g ≤ O a

variable {P : W.Opens} {R : Type u} [CommRing R] {ψ : R →+* Γ(W, P)} {IA : Ideal R} {G : Finset R}
  {O : R → W.Opens}

theorem IsPrincipalCover.inf_le_basicOpen (C : IsPrincipalCover P ψ IA G O) {a b : R} (ha : a ∈ G) (hb : b ∈ G) (g : Γ(W, O b))
    (hg : restrict (C.le b hb) (ψ a) = g * restrict (C.le b hb) (ψ b)) : O a ⊓ O b ≤ W.basicOpen g := by
  intro w hw
  have hwa : w ∈ O a := hw.1
  have hwb : w ∈ O b := hw.2
  obtain ⟨g', hg'⟩ := C.dvd a ha b (C.mem_ideal b hb)
  rw [W.mem_basicOpen g w hwb]
  have e1 := congrArg (fun s => W.presheaf.germ (O b) w hwb s) hg
  have e2 := congrArg (fun s => W.presheaf.germ (O a) w hwa s) hg'
  simp only [map_mul, germ_restrict] at e1 e2
  have hnz := germ_mem_nonZeroDivisors (C.isAffineOpen a ha) (C.mem_nonZeroDivisors a ha) w hwa
  rw [germ_restrict] at hnz
  refine isUnit_iff_exists_inv.mpr ⟨W.presheaf.germ (O a) w hwa g', ?_⟩
  have h0 : (W.presheaf.germ (O b) w hwb g * W.presheaf.germ (O a) w hwa g' - 1) *
      W.presheaf.germ P w (C.le a ha hwa) (ψ a) = 0 := by
    rw [sub_mul, one_mul, mul_assoc, ← e2, ← e1, sub_self]
  exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hnz).2 _ h0)

theorem IsPrincipalCover.restrict_mem_ideal (C : IsPrincipalCover P ψ IA G O) (L : W.IdealSheafData)
    (hL : ∀ b (hb : b ∈ G), ∀ c ∈ IA, restrict (C.le b hb) (ψ c) ∈ L.ideal ⟨O b, C.isAffineOpen b hb⟩)
    {a b : R} (ha : a ∈ G) (hb : b ∈ G) : restrict (C.le b hb) (ψ a) ∈ L.ideal ⟨O b, C.isAffineOpen b hb⟩ := by
  exact hL b hb a (C.mem_ideal a ha)

private theorem basicOpen_restrict {U V : W.Opens} (h : V ≤ U) (s : Γ(W, U)) :
    W.basicOpen (restrict h s) = V ⊓ W.basicOpen s :=
  W.basicOpen_res s (homOfLE h).op

theorem IsPrincipalCover.exists_extension [QuasiSeparatedSpace W] (C : IsPrincipalCover P ψ IA G O) (L J : W.IdealSheafData)
    (hL : ∀ b (hb : b ∈ G), ∀ c ∈ IA, restrict (C.le b hb) (ψ c) ∈ L.ideal ⟨O b, C.isAffineOpen b hb⟩)
    {a : R} (ha : a ∈ G) {t : Γ(W, O a)} (ht : t ∈ J.ideal ⟨O a, C.isAffineOpen a ha⟩) :
    ∃ (n : ℕ) (σ : Γ(W, P)),
      (∀ b (hb : b ∈ G), restrict (C.le b hb) σ ∈ (L ^ n * J).ideal ⟨O b, C.isAffineOpen b hb⟩) ∧
      restrict (C.le a ha) σ = restrict (C.le a ha) (ψ a) ^ n * t := by
  classical
  have hPc : IsCompact P.carrier := by
    have hPeq : (P : Set W) = ⋃ b ∈ (G : Set R), (O b : Set W) := by
      ext w
      constructor
      · intro hw
        obtain ⟨b, hb, hwb⟩ := C.covers w hw
        exact Set.mem_biUnion (Finset.mem_coe.mpr hb) hwb
      · intro hw
        obtain ⟨b, hb, hwb⟩ := Set.mem_iUnion₂.mp hw
        exact C.le b hb hwb
    show IsCompact (P : Set W)
    rw [hPeq]
    exact G.finite_toSet.isCompact_biUnion fun b hb => (C.isAffineOpen b hb).isCompact
  have hPqs : IsQuasiSeparated P.carrier := IsQuasiSeparated.of_quasiSeparatedSpace _
  have hDa : W.basicOpen (ψ a) ≤ O a := by
    intro w hw
    have hwP : w ∈ P := W.basicOpen_le (ψ a) hw
    obtain ⟨b, hb, hwb⟩ := C.covers w hwP
    obtain ⟨g, hg⟩ := C.dvd b hb a (C.mem_ideal a ha)
    apply C.basicOpen_le a ha b hb g hg
    have hw' : w ∈ W.basicOpen (restrict (C.le b hb) (ψ a)) := by
      rw [basicOpen_restrict]; exact ⟨hwb, hw⟩
    rw [hg, Scheme.basicOpen_mul] at hw'
    exact hw'.1
  obtain ⟨n₀, y, hy⟩ :=
    exists_eq_pow_mul_of_isCompact_of_isQuasiSeparated W P hPc hPqs (ψ a) (restrict hDa t)
  have hy' : restrict (W.basicOpen_le (ψ a)) y =
      restrict (W.basicOpen_le (ψ a)) (ψ a) ^ n₀ * restrict hDa t := hy
  have hyg : ∀ w (hw : w ∈ W.basicOpen (ψ a)), W.presheaf.germ P w (W.basicOpen_le _ hw) y =
      W.presheaf.germ P w (W.basicOpen_le _ hw) (ψ a) ^ n₀ * W.presheaf.germ (O a) w (hDa hw) t := by
    intro w hw
    have := congrArg (fun s => W.presheaf.germ _ w hw s) hy'
    simpa only [map_mul, map_pow, germ_restrict] using this
  have hya : restrict (C.le a ha) y = restrict (C.le a ha) (ψ a) ^ n₀ * t := by
    obtain ⟨k, hk⟩ := exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isAffineOpen W (C.isAffineOpen a ha)
      (restrict (C.le a ha) y - restrict (C.le a ha) (ψ a) ^ n₀ * t) (restrict (C.le a ha) (ψ a)) (by
        apply ext_of_germ
        intro w hw
        have hw' : w ∈ W.basicOpen (ψ a) := by
          have h' := hw
          rw [basicOpen_restrict] at h'
          exact h'.2
        change W.presheaf.germ _ w hw (restrict (W.basicOpen_le _) _) = W.presheaf.germ _ w hw 0
        simp only [map_zero, germ_restrict, map_sub, map_mul, map_pow]
        rw [hyg w hw', sub_self])
    rwa [mul_left_mem_nonZeroDivisors_eq_zero_iff (pow_mem (C.mem_nonZeroDivisors a ha) k),
      sub_eq_zero] at hk
  have hclaim : ∀ b (hb : b ∈ G), ∃ m : ℕ, ∀ M ≥ m,
      restrict (C.le b hb) (ψ a ^ M * y) ∈
        L.ideal ⟨O b, C.isAffineOpen b hb⟩ ^ (M + n₀) * J.ideal ⟨O b, C.isAffineOpen b hb⟩ := by
    intro b hb
    obtain ⟨g, hg⟩ := C.dvd b hb a (C.mem_ideal a ha)
    have hgO : W.basicOpen g ≤ O a := C.basicOpen_le a ha b hb g hg
    have hgb : W.basicOpen g ≤ O b := W.basicOpen_le g
    have htg : restrict hgO t ∈ J.ideal (W.affineBasicOpen (U := ⟨O b, C.isAffineOpen b hb⟩) g) :=
      J.ideal_le_comap_ideal (U := W.affineBasicOpen (U := ⟨O b, C.isAffineOpen b hb⟩) g)
        (V := ⟨O a, C.isAffineOpen a ha⟩) hgO ht
    rw [← J.map_ideal_basicOpen ⟨O b, C.isAffineOpen b hb⟩ g] at htg
    let _ : Algebra Γ(W, O b) Γ(W, W.basicOpen g) := (restrict hgb).toAlgebra
    have _ := (C.isAffineOpen b hb).isLocalization_basicOpen g
    obtain ⟨⟨⟨j, hj⟩, ⟨_, r, rfl⟩⟩, hjr⟩ :=
      (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers g) Γ(W, W.basicOpen g)).mp htg
    have hjr' : restrict hgO t * restrict hgb (g ^ r) = restrict hgb j := hjr
    obtain ⟨k, hk⟩ := exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isAffineOpen W (C.isAffineOpen b hb)
      (restrict (C.le b hb) (ψ a) ^ r * restrict (C.le b hb) y -
        restrict (C.le b hb) (ψ a) ^ n₀ * restrict (C.le b hb) (ψ b) ^ r * j)
      (restrict (C.le b hb) (ψ a)) (by
        apply ext_of_germ
        intro w hw
        have hw1 : w ∈ O b ∧ w ∈ W.basicOpen (ψ a) := by
          have h' := hw
          rw [basicOpen_restrict] at h'
          exact h'
        have hw2 : w ∈ W.basicOpen g := by
          have h' := hw
          rw [hg, Scheme.basicOpen_mul] at h'
          exact h'.1
        have e1 := congrArg (fun s => W.presheaf.germ (O b) w hw1.1 s) hg
        have e3 := congrArg (fun s => W.presheaf.germ _ w hw2 s) hjr'
        simp only [map_mul, map_pow, germ_restrict] at e1 e3
        change W.presheaf.germ _ w hw (restrict (W.basicOpen_le _) _) = W.presheaf.germ _ w hw 0
        simp only [map_zero, germ_restrict, map_sub, map_mul, map_pow]
        rw [hyg w hw1.2, ← e3, e1]
        ring)
    refine ⟨k + r, fun M hM => ?_⟩
    have hF := C.restrict_mem_ideal L hL ha hb
    have hB := hL b hb b (C.mem_ideal b hb)
    have hrel : restrict (C.le b hb) (ψ a) ^ k * (restrict (C.le b hb) (ψ a) ^ r * restrict (C.le b hb) y) =
        restrict (C.le b hb) (ψ a) ^ k *
          (restrict (C.le b hb) (ψ a) ^ n₀ * restrict (C.le b hb) (ψ b) ^ r * j) := by
      rw [mul_sub, sub_eq_zero] at hk
      exact hk
    obtain ⟨e, rfl⟩ : ∃ e, M = e + (k + r) := ⟨M - (k + r), by omega⟩
    have hsplit : restrict (C.le b hb) (ψ a ^ (e + (k + r)) * y) =
        (restrict (C.le b hb) (ψ a) ^ (e + k + n₀) * restrict (C.le b hb) (ψ b) ^ r) * j := by
      rw [map_mul, map_pow]
      linear_combination (restrict (C.le b hb) (ψ a) ^ e) * hrel
    rw [hsplit]
    refine Ideal.mul_mem_mul ?_ hj
    have hexp : e + (k + r) + n₀ = e + k + n₀ + r := by omega
    rw [hexp, pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hF _) (Ideal.pow_mem_pow hB r)
  choose! m hm using hclaim
  refine ⟨G.sup m + n₀, ψ a ^ G.sup m * y, fun b hb => ?_, ?_⟩
  · rw [ideal_pow_mul]
    exact hm b hb _ (Finset.le_sup hb)
  · rw [map_mul, map_pow, hya, pow_add]
    ring

theorem IsPrincipalCover.ideal_eq_span (C : IsPrincipalCover P ψ IA G O) (L : W.IdealSheafData)
    (hL : ∀ b (hb : b ∈ G), L.ideal ⟨O b, C.isAffineOpen b hb⟩ = Ideal.map ((restrict (C.le b hb)).comp ψ) IA)
    {a : R} (ha : a ∈ G) : L.ideal ⟨O a, C.isAffineOpen a ha⟩ = Ideal.span {restrict (C.le a ha) (ψ a)} := by
  apply le_antisymm
  · rw [hL a ha, Ideal.map_le_iff_le_comap]
    intro c hc
    obtain ⟨g, hg⟩ := C.dvd a ha c hc
    rw [Ideal.mem_comap, RingHom.comp_apply, hg]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  · rw [Ideal.span_le, Set.singleton_subset_iff, hL a ha]
    exact Ideal.mem_map_of_mem _ (C.mem_ideal a ha)

theorem IsPrincipalCover.exists_finset_le_span [QuasiSeparatedSpace W] (C : IsPrincipalCover P ψ IA G O) (L J : W.IdealSheafData)
    (hL : ∀ b (hb : b ∈ G), L.ideal ⟨O b, C.isAffineOpen b hb⟩ = Ideal.map ((restrict (C.le b hb)).comp ψ) IA)
    {a : R} (ha : a ∈ G) (hfg : (J.ideal ⟨O a, C.isAffineOpen a ha⟩).FG) :
    ∃ (d₁ : ℕ) (S : Finset Γ(W, P)),
      (∀ σ ∈ S, ∀ b (hb : b ∈ G), restrict (C.le b hb) σ ∈ (L ^ d₁ * J).ideal ⟨O b, C.isAffineOpen b hb⟩) ∧
      ∀ d ≥ d₁, (L ^ d * J).ideal ⟨O a, C.isAffineOpen a ha⟩ ≤
        Ideal.span ((fun σ => restrict (C.le a ha) (ψ a) ^ (d - d₁) * restrict (C.le a ha) σ) '' (S : Set Γ(W, P))) := by
  classical
  have hL' : ∀ b (hb : b ∈ G), ∀ c ∈ IA,
      restrict (C.le b hb) (ψ c) ∈ L.ideal ⟨O b, C.isAffineOpen b hb⟩ := fun b hb c hc => by
    rw [hL b hb]; exact Ideal.mem_map_of_mem _ hc
  obtain ⟨s, hs⟩ := hfg
  have hex : ∀ t ∈ J.ideal ⟨O a, C.isAffineOpen a ha⟩, ∃ (n : ℕ) (σ : Γ(W, P)),
      (∀ b (hb : b ∈ G), restrict (C.le b hb) σ ∈ (L ^ n * J).ideal ⟨O b, C.isAffineOpen b hb⟩) ∧
      restrict (C.le a ha) σ = restrict (C.le a ha) (ψ a) ^ n * t :=
    fun t ht => C.exists_extension L J hL' ha ht
  choose! n σ hσ using hex
  have hsJ : ∀ t ∈ s, t ∈ J.ideal ⟨O a, C.isAffineOpen a ha⟩ := fun t ht => hs ▸ Ideal.subset_span ht
  refine ⟨s.sup n, s.image (fun t => ψ a ^ (s.sup n - n t) * σ t), ?_, ?_⟩
  · intro σ' hσ' b hb
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hσ'
    have hnt : n t ≤ s.sup n := Finset.le_sup ht
    have h1 := (hσ t (hsJ t ht)).1 b hb
    rw [ideal_pow_mul] at h1 ⊢
    rw [map_mul, map_pow]
    have h2 := Ideal.mul_mem_mul (Ideal.pow_mem_pow (hL' b hb a (C.mem_ideal a ha)) (s.sup n - n t)) h1
    rwa [← mul_assoc, ← pow_add, Nat.sub_add_cancel hnt] at h2
  · intro d hd
    rw [ideal_pow_mul, C.ideal_eq_span L hL ha, Ideal.span_singleton_pow, ← hs, Ideal.span_mul_span,
      Ideal.span_le]
    rintro z ⟨u, hu, t, ht, rfl⟩
    rw [Set.mem_singleton_iff] at hu
    subst hu
    have hnt : n t ≤ s.sup n := Finset.le_sup ht
    refine Ideal.subset_span ⟨ψ a ^ (s.sup n - n t) * σ t, ?_, ?_⟩
    · rw [Finset.coe_image]; exact Set.mem_image_of_mem _ ht
    · simp only
      rw [map_mul, map_pow, (hσ t (hsJ t ht)).2, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
      congr 2
      omega

end Desingularization.FunctorialResolution.CartierPullback
