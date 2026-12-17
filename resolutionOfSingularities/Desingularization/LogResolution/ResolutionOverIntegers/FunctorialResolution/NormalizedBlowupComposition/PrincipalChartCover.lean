import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BlowupIsoOverDenseOpen
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus

variable {W : Scheme.{u}}

noncomputable abbrev restrict {U V : W.Opens} (h : V ≤ U) : Γ(W, U) →+* Γ(W, V) :=
  (W.presheaf.map (homOfLE h).op).hom

theorem germ_restrict {U V : W.Opens} (h : V ≤ U) (w : W) (hw : w ∈ V) (s : Γ(W, U)) :
    W.presheaf.germ V w hw (restrict h s) = W.presheaf.germ U w (h hw) s :=
  TopCat.Presheaf.germ_res_apply W.presheaf (homOfLE h) w hw s

theorem restrict_restrict {U V V' : W.Opens} (h : V ≤ U) (h' : V' ≤ V) (s : Γ(W, U)) :
    restrict h' (restrict h s) = restrict (h'.trans h) s := by
  simp only [restrict, ← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

theorem ext_of_germ_eq {V : W.Opens} (s t : Γ(W, V))
    (h : ∀ w (hw : w ∈ V), W.presheaf.germ V w hw s = W.presheaf.germ V w hw t) : s = t :=
  TopCat.Presheaf.section_ext W.sheaf V s t h

theorem germ_mem_nonZeroDivisors {V : W.Opens} (hV : IsAffineOpen V) {e : Γ(W, V)} (he : e ∈ nonZeroDivisors Γ(W, V))
    (w : W) (hw : w ∈ V) : W.presheaf.germ V w hw e ∈ nonZeroDivisors (W.presheaf.stalk w) := by
  have hloc := hV.isLocalization_stalk ⟨w, hw⟩
  let _ := TopCat.Presheaf.algebra_section_stalk W.presheaf (⟨w, hw⟩ : V)
  exact IsLocalization.nonZeroDivisors_le_comap (hV.primeIdealOf ⟨w, hw⟩).asIdeal.primeCompl _ he

theorem ideal_pow_mul (L J : W.IdealSheafData) (n : ℕ) (V : W.affineOpens) :
    (L ^ n * J).ideal V = L.ideal V ^ n * J.ideal V := by
  rw [Scheme.IdealSheafData.ideal_mul, Scheme.IdealSheafData.ideal_pow]
  rfl

structure IsPrincipalChartCover (P : W.Opens) {R : Type u} [CommRing R] (ψ : R →+* Γ(W, P)) (IA : Ideal R)
    (G : Finset R) (O : R → W.Opens) : Prop where
  hG : ∀ a ∈ G, a ∈ IA
  hO : ∀ a ∈ G, IsAffineOpen (O a)
  hle : ∀ a ∈ G, O a ≤ P
  hcov : ∀ w ∈ P, ∃ a ∈ G, w ∈ O a
  hnzd : ∀ a (ha : a ∈ G), restrict (hle a ha) (ψ a) ∈ nonZeroDivisors Γ(W, O a)
  hdiv : ∀ a (ha : a ∈ G), ∀ c ∈ IA, ∃ g, restrict (hle a ha) (ψ c) = g * restrict (hle a ha) (ψ a)
  hbo : ∀ a (ha : a ∈ G) b (hb : b ∈ G) (g : Γ(W, O b)),
    restrict (hle b hb) (ψ a) = g * restrict (hle b hb) (ψ b) → W.basicOpen g ≤ O a

variable {P : W.Opens} {R : Type u} [CommRing R] {ψ : R →+* Γ(W, P)} {IA : Ideal R} {G : Finset R}
  {O : R → W.Opens}

theorem IsPrincipalChartCover.inf_le_basicOpen (C : IsPrincipalChartCover P ψ IA G O) {a b : R} (ha : a ∈ G) (hb : b ∈ G) (g : Γ(W, O b))
    (hg : restrict (C.hle b hb) (ψ a) = g * restrict (C.hle b hb) (ψ b)) : O a ⊓ O b ≤ W.basicOpen g := by
  rintro w ⟨hwa, hwb⟩
  obtain ⟨g', hg'⟩ := C.hdiv a ha b (C.hG b hb)
  have hA := germ_mem_nonZeroDivisors (C.hO a ha) (C.hnzd a ha) w hwa
  have e1 := congrArg (W.presheaf.germ (O b) w hwb) hg
  have e2 := congrArg (W.presheaf.germ (O a) w hwa) hg'
  simp only [map_mul, germ_restrict] at e1 e2
  rw [germ_restrict] at hA
  have h0 : (W.presheaf.germ (O b) w hwb g * W.presheaf.germ (O a) w hwa g' - 1) *
      W.presheaf.germ P w (C.hle a ha hwa) (ψ a) = 0 := by
    rw [sub_mul, one_mul, mul_assoc, ← e2, ← e1, sub_self]
  have h1 := mem_nonZeroDivisors_iff_right.mp hA _ h0
  rw [sub_eq_zero] at h1
  exact (W.mem_basicOpen g w hwb).mpr (isUnit_iff_exists_inv.mpr ⟨_, h1⟩)

theorem IsPrincipalChartCover.restrict_mem_ideal (C : IsPrincipalChartCover P ψ IA G O) (L : W.IdealSheafData)
    (hL : ∀ b (hb : b ∈ G), ∀ c ∈ IA, restrict (C.hle b hb) (ψ c) ∈ L.ideal ⟨O b, C.hO b hb⟩)
    {a b : R} (ha : a ∈ G) (hb : b ∈ G) : restrict (C.hle b hb) (ψ a) ∈ L.ideal ⟨O b, C.hO b hb⟩ :=
  hL b hb a (C.hG a ha)

theorem IsPrincipalChartCover.exists_section_restrict_eq_pow_mul [QuasiSeparatedSpace W] (C : IsPrincipalChartCover P ψ IA G O) (L J : W.IdealSheafData)
    (hL : ∀ b (hb : b ∈ G), ∀ c ∈ IA, restrict (C.hle b hb) (ψ c) ∈ L.ideal ⟨O b, C.hO b hb⟩)
    {a : R} (ha : a ∈ G) {t : Γ(W, O a)} (ht : t ∈ J.ideal ⟨O a, C.hO a ha⟩) :
    ∃ (n : ℕ) (σ : Γ(W, P)),
      (∀ b (hb : b ∈ G), restrict (C.hle b hb) σ ∈ (L ^ n * J).ideal ⟨O b, C.hO b hb⟩) ∧
      restrict (C.hle a ha) σ = restrict (C.hle a ha) (ψ a) ^ n * t := by
  have hg : ∀ b (hb : b ∈ G), ∃ g : Γ(W, O b), restrict (C.hle b hb) (ψ a) = g * restrict (C.hle b hb) (ψ b) :=
    fun b hb => C.hdiv b hb a (C.hG a ha)
  choose g hg using hg
  have hDa : ∀ b (hb : b ∈ G), W.basicOpen (g b hb) ≤ O a := fun b hb => C.hbo a ha b hb _ (hg b hb)
  have hDb : ∀ b (hb : b ∈ G), W.basicOpen (g b hb) ≤ O b := fun b hb => W.basicOpen_le _
  have hDaff : ∀ b (hb : b ∈ G), IsAffineOpen (W.basicOpen (g b hb)) :=
    fun b hb => (C.hO b hb).basicOpen _
  have hτ : ∀ b (hb : b ∈ G), ∃ (k : ℕ) (τ : Γ(W, O b)), τ ∈ J.ideal ⟨O b, C.hO b hb⟩ ∧
      restrict (hDb b hb) τ = restrict (hDa b hb) t * restrict (hDb b hb) (g b hb) ^ k := by
    intro b hb
    have hx : restrict (hDa b hb) t ∈ J.ideal ⟨_, hDaff b hb⟩ :=
      J.ideal_le_comap_ideal (U := ⟨_, hDaff b hb⟩) (V := ⟨O a, C.hO a ha⟩) (hDa b hb) ht
    rw [← J.map_ideal (U := ⟨_, hDaff b hb⟩) (V := ⟨O b, C.hO b hb⟩) (hDb b hb)] at hx
    have := (C.hO b hb).isLocalization_basicOpen (g b hb)
    obtain ⟨⟨⟨τ, hτ⟩, ⟨m, k, rfl⟩⟩, e⟩ :=
      (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers (g b hb)) Γ(W, W.basicOpen (g b hb))).1 hx
    refine ⟨k, τ, hτ, ?_⟩
    rw [← map_pow]
    exact e.symm
  choose k τ hτJ hτ using hτ
  classical
  let K : ℕ := G.attach.sup (fun b => k b.1 b.2)
  have hK : ∀ b (hb : b ∈ G), k b hb ≤ K := fun b hb =>
    Finset.le_sup (f := fun b : G => k b.1 b.2) (Finset.mem_attach G ⟨b, hb⟩)
  let τ' : ∀ b, b ∈ G → Γ(W, O b) := fun b hb => g b hb ^ (K - k b hb) * τ b hb
  have hτ'J : ∀ b (hb : b ∈ G), τ' b hb ∈ J.ideal ⟨O b, C.hO b hb⟩ :=
    fun b hb => Ideal.mul_mem_left _ _ (hτJ b hb)
  have hτ' : ∀ b (hb : b ∈ G), restrict (hDb b hb) (τ' b hb) = restrict (hDa b hb) t * restrict (hDb b hb) (g b hb) ^ K := by
    intro b hb
    simp only [τ', map_mul, map_pow, hτ b hb]
    rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel (hK b hb)]
  let ς : ∀ b, b ∈ G → Γ(W, O b) := fun b hb => restrict (C.hle b hb) (ψ b) ^ K * τ' b hb
  have PW : ∀ b (hb : b ∈ G) w (hwa : w ∈ O a) (hwb : w ∈ O b),
      W.presheaf.germ (O b) w hwb (ς b hb) =
        W.presheaf.germ P w (C.hle a ha hwa) (ψ a) ^ K * W.presheaf.germ (O a) w hwa t := by
    intro b hb w hwa hwb
    have hwD : w ∈ W.basicOpen (g b hb) := C.inf_le_basicOpen ha hb _ (hg b hb) ⟨hwa, hwb⟩
    have e1 := congrArg (W.presheaf.germ _ w hwD) (hτ' b hb)
    have e2 := congrArg (W.presheaf.germ (O b) w hwb) (hg b hb)
    simp only [map_mul, map_pow, germ_restrict] at e1 e2
    simp only [ς, map_mul, map_pow, germ_restrict]
    rw [e1, e2]
    ring
  have hN : ∀ b (hb : b ∈ G) c (hc : c ∈ G), ∃ N : ℕ,
      restrict (inf_le_left : O b ⊓ O c ≤ O b) (g b hb) ^ N *
        (restrict (inf_le_left : O b ⊓ O c ≤ O b) (ς b hb) - restrict (inf_le_right : O b ⊓ O c ≤ O c) (ς c hc)) = 0 := by
    intro b hb c hc
    have hcpt : IsCompact ((O b ⊓ O c : W.Opens) : Set W) :=
      QuasiSeparatedSpace.inter_isCompact _ _ (O b).2 (C.hO b hb).isCompact (O c).2 (C.hO c hc).isCompact
    refine exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isCompact W hcpt _ _ ?_
    apply ext_of_germ_eq
    intro w hw
    have hw' := hw
    rw [Scheme.basicOpen_res] at hw'
    obtain ⟨⟨hwb, hwc⟩, hwg⟩ := hw'
    have hwa : w ∈ O a := hDa b hb hwg
    rw [map_zero]
    show W.presheaf.germ _ w hw (restrict (W.basicOpen_le _) _) = 0
    simp only [germ_restrict, map_sub, PW b hb w hwa hwb, PW c hc w hwa hwc, sub_self]
  choose N hN using hN
  let N₀ : ℕ := G.attach.sup (fun b => G.attach.sup (fun c => N b.1 b.2 c.1 c.2))
  have hN₀ : ∀ b (hb : b ∈ G) c (hc : c ∈ G), N b hb c hc ≤ N₀ := fun b hb c hc =>
    (Finset.le_sup (f := fun c : G => N b hb c.1 c.2) (Finset.mem_attach G ⟨c, hc⟩)).trans
      (Finset.le_sup (f := fun b : G => G.attach.sup (fun c => N b.1 b.2 c.1 c.2))
        (Finset.mem_attach G ⟨b, hb⟩))
  let ς' : ∀ b, b ∈ G → Γ(W, O b) := fun b hb => restrict (C.hle b hb) (ψ a) ^ N₀ * ς b hb
  have hcompat : ∀ b (hb : b ∈ G) c (hc : c ∈ G),
      restrict (inf_le_left : O b ⊓ O c ≤ O b) (ς' b hb) = restrict (inf_le_right : O b ⊓ O c ≤ O c) (ς' c hc) := by
    intro b hb c hc
    rw [← sub_eq_zero]
    have e0 : restrict (inf_le_left : O b ⊓ O c ≤ O b) (restrict (C.hle b hb) (ψ a)) =
        restrict (inf_le_left : O b ⊓ O c ≤ O b) (g b hb) *
          restrict (inf_le_left : O b ⊓ O c ≤ O b) (restrict (C.hle b hb) (ψ b)) := by
      rw [hg b hb, map_mul]
    have e1 : restrict (inf_le_right : O b ⊓ O c ≤ O c) (restrict (C.hle c hc) (ψ a)) =
        restrict (inf_le_left : O b ⊓ O c ≤ O b) (restrict (C.hle b hb) (ψ a)) := by
      rw [restrict_restrict, restrict_restrict]
    have hz : restrict (inf_le_left : O b ⊓ O c ≤ O b) (g b hb) ^ N₀ *
        (restrict (inf_le_left : O b ⊓ O c ≤ O b) (ς b hb) - restrict (inf_le_right : O b ⊓ O c ≤ O c) (ς c hc)) = 0 := by
      rw [← Nat.sub_add_cancel (hN₀ b hb c hc), pow_add, mul_assoc, hN b hb c hc, mul_zero]
    simp only [ς', map_mul, map_pow]
    rw [e1, ← mul_sub, e0, mul_pow, mul_comm (restrict _ (g b hb) ^ N₀), mul_assoc, hz, mul_zero]
  have hcover : P ≤ iSup (fun i : G => O i.1) := by
    intro w hw
    obtain ⟨b, hb, hwb⟩ := C.hcov w hw
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨b, hb⟩, hwb⟩
  obtain ⟨σ, hσ, -⟩ := TopCat.Sheaf.existsUnique_gluing' W.sheaf (fun i : G => O i.1) P
    (fun i => homOfLE (C.hle i.1 i.2)) hcover (fun i => ς' i.1 i.2)
    (fun i j => hcompat i.1 i.2 j.1 j.2)
  have hσ' : ∀ b (hb : b ∈ G), restrict (C.hle b hb) σ = ς' b hb := fun b hb => hσ ⟨b, hb⟩
  have hςa : ς a ha = restrict (C.hle a ha) (ψ a) ^ K * t := by
    apply ext_of_germ_eq
    intro w hw
    rw [PW a ha w hw hw]
    simp only [map_mul, map_pow, germ_restrict]
  refine ⟨N₀ + K, σ, ?_, ?_⟩
  · intro b hb
    rw [hσ' b hb, ideal_pow_mul, pow_add]
    show restrict _ (ψ a) ^ N₀ * (restrict _ (ψ b) ^ K * τ' b hb) ∈ _
    rw [← mul_assoc]
    exact Ideal.mul_mem_mul (Ideal.mul_mem_mul (Ideal.pow_mem_pow (C.restrict_mem_ideal L hL ha hb) _)
      (Ideal.pow_mem_pow (C.restrict_mem_ideal L hL hb hb) _)) (hτ'J b hb)
  · rw [hσ' a ha]
    show restrict _ (ψ a) ^ N₀ * ς a ha = _
    rw [hςa, pow_add, mul_assoc]

theorem IsPrincipalChartCover.ideal_eq_span_singleton (C : IsPrincipalChartCover P ψ IA G O) (L : W.IdealSheafData)
    (hL : ∀ b (hb : b ∈ G), L.ideal ⟨O b, C.hO b hb⟩ = Ideal.map ((restrict (C.hle b hb)).comp ψ) IA)
    {a : R} (ha : a ∈ G) : L.ideal ⟨O a, C.hO a ha⟩ = Ideal.span {restrict (C.hle a ha) (ψ a)} := by
  rw [hL a ha]
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro c hc
    obtain ⟨g, e⟩ := C.hdiv a ha c hc
    rw [Ideal.mem_comap, RingHom.comp_apply, e]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_map_of_mem ((restrict (C.hle a ha)).comp ψ) (C.hG a ha)

theorem IsPrincipalChartCover.exists_finset_ideal_le_span [QuasiSeparatedSpace W] (C : IsPrincipalChartCover P ψ IA G O) (L J : W.IdealSheafData)
    (hL : ∀ b (hb : b ∈ G), L.ideal ⟨O b, C.hO b hb⟩ = Ideal.map ((restrict (C.hle b hb)).comp ψ) IA)
    {a : R} (ha : a ∈ G) (hfg : (J.ideal ⟨O a, C.hO a ha⟩).FG) :
    ∃ (d₁ : ℕ) (S : Finset Γ(W, P)),
      (∀ σ ∈ S, ∀ b (hb : b ∈ G), restrict (C.hle b hb) σ ∈ (L ^ d₁ * J).ideal ⟨O b, C.hO b hb⟩) ∧
      ∀ d ≥ d₁, (L ^ d * J).ideal ⟨O a, C.hO a ha⟩ ≤
        Ideal.span ((fun σ => restrict (C.hle a ha) (ψ a) ^ (d - d₁) * restrict (C.hle a ha) σ) '' (S : Set Γ(W, P))) := by
  classical
  have hL' : ∀ b (hb : b ∈ G), ∀ c ∈ IA, restrict (C.hle b hb) (ψ c) ∈ L.ideal ⟨O b, C.hO b hb⟩ := by
    intro b hb c hc
    rw [hL b hb]
    exact Ideal.mem_map_of_mem ((restrict (C.hle b hb)).comp ψ) hc
  obtain ⟨T, hT⟩ := hfg
  have hext : ∀ t ∈ T, ∃ (n : ℕ) (σ : Γ(W, P)),
      (∀ b (hb : b ∈ G), restrict (C.hle b hb) σ ∈ (L ^ n * J).ideal ⟨O b, C.hO b hb⟩) ∧
      restrict (C.hle a ha) σ = restrict (C.hle a ha) (ψ a) ^ n * t := fun t ht =>
    C.exists_section_restrict_eq_pow_mul L J hL' ha (hT ▸ Ideal.subset_span ht)
  choose n σ hσM hσ using hext
  let d₁ : ℕ := T.attach.sup (fun t => n t.1 t.2)
  have hd₁ : ∀ t (ht : t ∈ T), n t ht ≤ d₁ := fun t ht =>
    Finset.le_sup (f := fun t : T => n t.1 t.2) (Finset.mem_attach T ⟨t, ht⟩)
  let σ' : T → Γ(W, P) := fun t => ψ a ^ (d₁ - n t.1 t.2) * σ t.1 t.2
  refine ⟨d₁, T.attach.image σ', ?_, ?_⟩
  · intro s hs b hb
    obtain ⟨⟨t, ht⟩, -, rfl⟩ := Finset.mem_image.1 hs
    have h1 := Ideal.mul_mem_mul (Ideal.pow_mem_pow (C.restrict_mem_ideal L hL' ha hb) (d₁ - n t ht)) (hσM t ht b hb)
    rw [ideal_pow_mul, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (hd₁ t ht)] at h1
    rw [ideal_pow_mul]
    simpa [σ', map_mul, map_pow] using h1
  · intro d hd
    rw [ideal_pow_mul, C.ideal_eq_span_singleton L hL ha, Ideal.span_singleton_pow, ← hT, Ideal.span_mul_span',
      Ideal.span_le]
    rintro _ ⟨x, hx, t, ht, rfl⟩
    rw [Set.mem_singleton_iff] at hx
    subst hx
    refine Ideal.subset_span ⟨σ' ⟨t, ht⟩, by simp, ?_⟩
    simp only [σ', map_mul, map_pow, hσ t ht]
    rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
    congr 2
    have := hd₁ t ht
    omega

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus
