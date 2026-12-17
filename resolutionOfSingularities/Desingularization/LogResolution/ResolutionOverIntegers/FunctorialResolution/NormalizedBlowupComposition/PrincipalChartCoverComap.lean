import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.PrincipalChartCover
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus

variable {X W : Scheme.{u}}

theorem mem_map_ideal_of_restrict_mem (π : W ⟶ X) [QuasiCompact π] (M : W.IdealSheafData) (U : X.affineOpens)
    {IA : Ideal Γ(X, U.1)} {G : Finset Γ(X, U.1)} {O : Γ(X, U.1) → W.Opens}
    (C : IsPrincipalChartCover (π ⁻¹ᵁ U.1) (π.app U.1).hom IA G O) (r : Γ(X, U.1))
    (h : ∀ b (hb : b ∈ G), restrict (C.hle b hb) ((π.app U.1).hom r) ∈ M.ideal ⟨O b, C.hO b hb⟩) :
    r ∈ (M.map π).ideal U := by
  rw [Scheme.IdealSheafData.map, Scheme.Hom.ker_apply, RingHom.mem_ker, Scheme.Hom.comp_app]
  change (M.subschemeι.app (π ⁻¹ᵁ U.1)).hom ((π.app U.1).hom r) = 0
  set ι := M.subschemeι
  apply ext_of_germ_eq
  intro z hz
  rw [map_zero]
  obtain ⟨b, hb, hzb⟩ := C.hcov (ι z) hz
  have hker : restrict (C.hle b hb) ((π.app U.1).hom r) ∈ RingHom.ker (ι.app (O b)).hom := by
    have := h b hb
    rwa [← M.ker_subschemeι, Scheme.Hom.ker_apply] at this
  rw [RingHom.mem_ker] at hker
  have e1 := ι.germ_stalkMap_apply (π ⁻¹ᵁ U.1) z hz ((π.app U.1).hom r)
  have e2 := ι.germ_stalkMap_apply (O b) z hzb (restrict (C.hle b hb) ((π.app U.1).hom r))
  refine e1.symm.trans ?_
  rw [← germ_restrict (C.hle b hb) (ι z) hzb, e2, hker, map_zero]

theorem comap_ideal_eq_map_restrict_app (π : W ⟶ X) (I : X.IdealSheafData) (U : X.affineOpens) (V : W.affineOpens)
    (h : V.1 ≤ π ⁻¹ᵁ U.1) :
    (I.comap π).ideal V = Ideal.map ((restrict h).comp (π.app U.1).hom) (I.ideal U) := by
  rw [Scheme.IdealSheafData.comap_ideal_eq_map_appLE I π U V h]
  rfl

theorem exists_ideal_pow_mul_le_comap_map (π : W ⟶ X) [QuasiCompact π] [QuasiSeparatedSpace W] (I : X.IdealSheafData)
    (J : W.IdealSheafData) (U : X.affineOpens) {G : Finset Γ(X, U.1)} {O : Γ(X, U.1) → W.Opens}
    (C : IsPrincipalChartCover (π ⁻¹ᵁ U.1) (π.app U.1).hom (I.ideal U) G O)
    (hfg : ∀ a (ha : a ∈ G), (J.ideal ⟨O a, C.hO a ha⟩).FG)
    (hPowMul : ∀ s : Γ(W, π ⁻¹ᵁ U.1), ∃ m : ℕ, ∀ y ∈ I.ideal U ^ m, ∃ r,
      (π.app U.1).hom y * s = (π.app U.1).hom r)
    {a : Γ(X, U.1)} (ha : a ∈ G) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ((I.comap π) ^ d * J).ideal ⟨O a, C.hO a ha⟩ ≤
      ((((I.comap π) ^ d * J).map π).comap π).ideal ⟨O a, C.hO a ha⟩ := by
  classical
  set L := I.comap π with hLdef
  set ψ := (π.app U.1).hom with hψ
  have hL : ∀ b (hb : b ∈ G), L.ideal ⟨O b, C.hO b hb⟩ = Ideal.map ((restrict (C.hle b hb)).comp ψ) (I.ideal U) :=
    fun b hb => comap_ideal_eq_map_restrict_app π I U ⟨O b, C.hO b hb⟩ (C.hle b hb)
  obtain ⟨d₁, S, hSM, hgen⟩ := C.exists_finset_ideal_le_span L J hL ha (hfg a ha)
  have hm : ∀ σ : S, ∃ m : ℕ, ∀ y ∈ I.ideal U ^ m, ∃ r, ψ y * σ.1 = ψ r := fun σ => hPowMul σ.1
  choose m hm using hm
  let m₀ : ℕ := S.attach.sup m
  have hm₀ : ∀ σ (hσ : σ ∈ S), ∀ y ∈ I.ideal U ^ m₀, ∃ r, ψ y * σ = ψ r := fun σ hσ y hy =>
    hm ⟨σ, hσ⟩ y (Ideal.pow_le_pow_right (Finset.le_sup (f := m) (Finset.mem_attach S ⟨σ, hσ⟩)) hy)
  refine ⟨d₁ + m₀, fun d hd => ?_⟩
  rw [Scheme.IdealSheafData.comap_ideal_eq_map_appLE _ π U ⟨O a, C.hO a ha⟩ (C.hle a ha)]
  have hsplit : (L ^ d * J).ideal ⟨O a, C.hO a ha⟩ =
      L.ideal ⟨O a, C.hO a ha⟩ ^ m₀ * (L ^ (d - m₀) * J).ideal ⟨O a, C.hO a ha⟩ := by
    rw [ideal_pow_mul, ideal_pow_mul, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega)]
  rw [hsplit, hL a ha, ← Ideal.map_pow]
  refine (Ideal.mul_mono_right (hgen (d - m₀) (by omega))).trans ?_
  rw [Ideal.map, Ideal.span_mul_span', Ideal.span_le]
  rintro _ ⟨p, ⟨y, hy, rfl⟩, q, ⟨σ, hσ, rfl⟩, rfl⟩
  obtain ⟨r, hr⟩ := hm₀ σ hσ y hy
  set e := d - m₀ - d₁ with he
  have key : (restrict (C.hle a ha)).comp ψ y * (restrict (C.hle a ha) (ψ a) ^ e * restrict (C.hle a ha) σ) =
      (π.appLE U.1 (O a) (C.hle a ha)).hom (a ^ e * r) := by
    change _ = restrict (C.hle a ha) (ψ (a ^ e * r))
    rw [map_mul, map_pow, ← hr, RingHom.comp_apply]
    simp only [map_mul, map_pow]
    ring
  simp only [SetLike.mem_coe]
  rw [key]
  refine Ideal.mem_map_of_mem _ (mem_map_ideal_of_restrict_mem π _ U C _ fun b hb => ?_)
  have hya : restrict (C.hle b hb) (ψ y) ∈ L.ideal ⟨O b, C.hO b hb⟩ ^ m₀ := by
    rw [hL b hb, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem ((restrict (C.hle b hb)).comp ψ) hy
  have haa : restrict (C.hle b hb) (ψ a) ∈ L.ideal ⟨O b, C.hO b hb⟩ := by
    rw [hL b hb]
    exact Ideal.mem_map_of_mem ((restrict (C.hle b hb)).comp ψ) (C.hG a ha)
  have hσb := hSM σ hσ b hb
  rw [ideal_pow_mul] at hσb
  have hd' : d = e + m₀ + d₁ := by omega
  have hmem := Ideal.mul_mem_mul (Ideal.mul_mem_mul (Ideal.pow_mem_pow haa e) hya) hσb
  have hid : (L ^ d * J).ideal ⟨O b, C.hO b hb⟩ =
      (L.ideal ⟨O b, C.hO b hb⟩ ^ e * L.ideal ⟨O b, C.hO b hb⟩ ^ m₀) *
        (L.ideal ⟨O b, C.hO b hb⟩ ^ d₁ * J.ideal ⟨O b, C.hO b hb⟩) := by
    rw [ideal_pow_mul, hd', pow_add, pow_add, mul_assoc]
  rw [hid]
  convert hmem using 1
  simp only [map_mul, map_pow]
  rw [← hr, map_mul, mul_assoc]

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.GeneratorLocus
