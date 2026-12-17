import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.TranscendenceDegreeQuotient
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.TranscendenceDegree
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

variable {Λ : Type u} [CommRing Λ] [IsDomain Λ] {L : Type u} [Field L] [Algebra Λ L] [FaithfulSMul Λ L]
  {K' : Type u} [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']

theorem trdeg_residueField_eq_of_localizationAt (A : Subalgebra Λ L) (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (P : Ideal A) (hP : P.IsPrime)
    (ρ : localizationAt A P →ₐ[Λ] K') (hker : ∀ x : localizationAt A P, ρ x = 0 ↔ ¬ IsUnitIn (localizationAt A P) (x : L))
    (hsurj : Function.Surjective ρ) (f : L) (hf0 : f ≠ 0) (hmax : nonUnitsIn (localizationAt A P) = spanIn (localizationAt A P) {f})
    (n : ℕ) (htr : Algebra.trdeg Λ L = n + 1) : Algebra.trdeg Λ K' = n := by
  letI := FractionRing.liftAlgebra Λ L
  letI := FractionRing.liftAlgebra Λ K'
  set B := Algebra.adjoin (FractionRing Λ) (A : Set L) with hBdef
  have hAB : ∀ x ∈ A, x ∈ B := fun x hx => Algebra.subset_adjoin hx
  have hBη : ∀ x ∈ B, x ∈ localizationAt A P := mem_of_mem_adjoin_fractionRing hker (fun x hx => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt A P hx)
  set ψ := residueAlgHom hker B hBη with hψ
  have hq : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime ψ
  have hft : Algebra.FiniteType (FractionRing Λ) B := (Subalgebra.fg_iff_finiteType B).1 (fg_adjoin_fractionRing hA.1)
  have hnoeth : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing (FractionRing Λ) B
  have hfrL : ∀ z : L, ∃ a ∈ B, ∃ b ∈ B, z = a / b := fun z => by
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hA.2.1 z
    exact ⟨a, hAB a ha, b, hAB b hb, rfl⟩
  have htrB : Algebra.trdeg (FractionRing Λ) (FractionRing B) = ((n + 1 : ℕ) : Cardinal) := by
    rw [trdeg_fractionRing_of_forall_eq_div B hfrL, ← trdeg_fractionRing_eq, htr]; push_cast; rfl
  obtain ⟨h, d, hh, hd, hs⟩ := Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.HomogeneousPolynomialFrame.dimensionFormula (FractionRing Λ) B (n + 1) htrB
    (RingHom.ker ψ) hq
  have hfrK : ∀ z : K', ∃ a b : B, z = ψ a / ψ b := by
    intro z
    obtain ⟨y, rfl⟩ := hsurj z
    obtain ⟨a, b, hb, hy⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.SeparatedLocalization.mem_localizationAt_iff hP).1 y.2
    have hbU := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.SeparatedLocalization.isUnitIn_localizationAt_of_notMem (p := P) hb
    refine ⟨⟨a, hAB _ a.2⟩, ⟨b, hAB _ b.2⟩, ?_⟩
    have hρb : ρ ⟨b, hBη _ (hAB _ b.2)⟩ ≠ 0 := fun h0 => (hker _).1 h0 hbU
    rw [residueAlgHom_apply, residueAlgHom_apply, eq_div_iff hρb, ← map_mul]
    congr 1
    apply Subtype.ext
    simp only [Subalgebra.coe_mul]
    rw [hy, div_mul_cancel₀ _ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.SeparatedLocalization.coe_ne_zero_of_notMem hb)]
  have hdK : Algebra.trdeg (FractionRing Λ) K' = d := by rw [← trdeg_fractionRing_quotient_ker ψ hfrK]; exact hd
  have hfN : f ∈ nonUnitsIn (localizationAt A P) := by rw [hmax]; exact Submodule.subset_span rfl
  obtain ⟨a0, b0, hb0, hf⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.SeparatedLocalization.mem_localizationAt_iff hP).1 hfN.1
  have hb0U := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.SeparatedLocalization.isUnitIn_localizationAt_of_notMem (p := P) hb0
  have hb0ne := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.SeparatedLocalization.coe_ne_zero_of_notMem hb0
  have ha0 : (a0 : L) = f * b0 := by rw [hf, div_mul_cancel₀ _ hb0ne]
  set a0' : B := ⟨a0, hAB _ a0.2⟩ with ha0'
  have ha0q : a0' ∈ RingHom.ker ψ := by
    rw [RingHom.mem_ker, residueAlgHom_apply]
    have e : (⟨(a0' : L), hBη _ a0'.2⟩ : localizationAt A P) = ⟨f, hfN.1⟩ * ⟨b0, hBη _ (hAB _ b0.2)⟩ :=
      Subtype.ext (by simp [a0', ha0])
    rw [e, map_mul, (hker _).2 hfN.2, zero_mul]
  have ha0ne : a0' ≠ 0 := fun h0 => by
    have h1 : (a0 : L) = 0 := congrArg Subtype.val h0
    rw [ha0] at h1; exact mul_ne_zero hf0 hb0ne h1
  have hqne : RingHom.ker ψ ≠ ⊥ := fun h0 => ha0ne (by rw [h0] at ha0q; exact (Ideal.mem_bot).1 ha0q)
  have hmin : RingHom.ker ψ ∈ (Ideal.span {a0'}).minimalPrimes := by
    refine ⟨⟨hq, (Ideal.span_singleton_le_iff_mem _).2 ha0q⟩, ?_⟩
    intro q' hq' hle
    obtain ⟨hq'p, hspan⟩ := hq'
    intro x hx
    rw [RingHom.mem_ker, residueAlgHom_apply] at hx
    have hxn : (x : L) ∈ nonUnitsIn (localizationAt A P) := ⟨hBη _ x.2, (hker _).1 hx⟩
    rw [hmax] at hxn
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hxn
    obtain ⟨c, d', hd', hrc⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.SeparatedLocalization.mem_localizationAt_iff hP).1 r.2
    have hd'ne := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.SeparatedLocalization.coe_ne_zero_of_notMem hd'
    have hxL : (x : L) = r * f := by rw [← hr, Subalgebra.smul_def, smul_eq_mul]
    have key : x * (⟨d', hAB _ d'.2⟩ * ⟨b0, hAB _ b0.2⟩ : B) = ⟨c, hAB _ c.2⟩ * a0' := by
      apply Subtype.ext
      simp only [Subalgebra.coe_mul, ha0']
      rw [hxL, hrc, hf]; field_simp
    have hm : x * (⟨d', hAB _ d'.2⟩ * ⟨b0, hAB _ b0.2⟩ : B) ∈ q' := by
      rw [key]; exact q'.mul_mem_left _ (hspan (Ideal.mem_span_singleton_self _))
    rcases hq'p.mem_or_mem hm with h1 | h1
    · exact h1
    · exfalso
      have h2 := hle h1
      rw [RingHom.mem_ker, map_mul, residueAlgHom_apply, residueAlgHom_apply] at h2
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact (hker _).1 h3 (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.SeparatedLocalization.isUnitIn_localizationAt_of_notMem (p := P) hd')
      · exact (hker _).1 h3 hb0U
  have hle1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {a0'}) _ hmin
  have hne0 : (RingHom.ker ψ).height ≠ 0 := fun h0 => hqne ((Ideal.height_eq_zero_iff_eq_bot).1 h0)
  rw [hh] at hle1 hne0
  have h1 : h = 1 := by
    have h2 : h ≤ 1 := by exact_mod_cast hle1
    have h3 : h ≠ 0 := fun e => hne0 (by simp [e])
    omega
  have hdn : d = n := by omega
  rw [trdeg_fractionRing_eq, hdK, hdn]

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.TranscendenceDegree
