import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.KernelAndSeparabilityConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityOfEqualTrdeg.KernelAndSeparability
open Polynomial
section
universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityOfEqualTrdeg.subsingleton_kaehlerDifferential_of_span {Λ B K L : Type u} [CommRing Λ] [CommRing B] [IsDomain B] [Algebra Λ B]
    [Field K] [Field L] [Algebra B L] [IsFractionRing B L] [Algebra K L] [Algebra Λ L]
    [IsScalarTower Λ B L] [Algebra Λ K] [IsScalarTower Λ K L] {n : ℕ} (u : Fin n → B)
    (hu : ∀ i, algebraMap B L (u i) ∈ (algebraMap K L).range) (xp : B) (hxp : xp ≠ 0)
    (hspan : Submodule.span (Localization.Away xp) (Set.range fun i =>
      KaehlerDifferential.D Λ (Localization.Away xp) (algebraMap B _ (u i))) = ⊤) :
    Subsingleton Ω[L⁄K] := by
  have hinj : Function.Injective (algebraMap B L) := IsFractionRing.injective B _
  have hu' : IsUnit (algebraMap B L xp) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ hinj).mpr hxp)
  let _ : Algebra (Localization.Away xp) L :=
    (IsLocalization.Away.lift (S := Localization.Away xp) xp hu').toAlgebra
  have hj : ∀ b : B, algebraMap (Localization.Away xp) L
      (algebraMap B (Localization.Away xp) b) = algebraMap B L b := fun b =>
    IsLocalization.lift_eq _ b
  have : IsScalarTower Λ (Localization.Away xp) L := .of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply Λ B (Localization.Away xp), hj,
      ← IsScalarTower.algebraMap_apply]
  have : SMulCommClass K (Localization.Away xp) L :=
    ⟨fun a b c => by simp only [Algebra.smul_def]; ring⟩
  set φ := KaehlerDifferential.map Λ K (Localization.Away xp) L
  have hgen : ∀ i, φ (KaehlerDifferential.D Λ (Localization.Away xp) (algebraMap B _ (u i))) = 0 := by
    intro i
    rw [KaehlerDifferential.map_D, hj]
    obtain ⟨k, hk⟩ := hu i
    rw [← hk, Derivation.map_algebraMap]
  have hall : ∀ y : Localization.Away xp, KaehlerDifferential.D K L (algebraMap _ L y) = 0 := by
    intro y
    rw [← KaehlerDifferential.map_D Λ K]
    have : (⊤ : Submodule (Localization.Away xp) _) ≤ LinearMap.ker φ := by
      rw [← hspan, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hgen i
    exact this trivial
  have hB : ∀ b : B, KaehlerDifferential.D K L (algebraMap B L b) = 0 := fun b => by
    rw [← hj]; exact hall _
  have h0 : ∀ x : L, KaehlerDifferential.D K L x = 0 := by
    intro x
    obtain ⟨a, c, hc, rfl⟩ := IsFractionRing.div_surjective (A := B) x
    have hc' : algebraMap B L c ≠ 0 := (map_ne_zero_iff _ hinj).mpr (nonZeroDivisors.ne_zero hc)
    have hmul : algebraMap B L a / algebraMap B L c * algebraMap B L c = algebraMap B L a :=
      div_mul_cancel₀ _ hc'
    have := congrArg (KaehlerDifferential.D K L) hmul
    rw [Derivation.leibniz, hB, hB, smul_zero, zero_add] at this
    exact (smul_eq_zero.mp this).resolve_left hc'
  have htop : (⊤ : Submodule L Ω[L⁄K]) = ⊥ := by
    rw [← KaehlerDifferential.span_range_derivation, Submodule.span_eq_bot]
    rintro _ ⟨x, rfl⟩
    exact h0 x
  exact subsingleton_of_forall_eq 0 fun w => by
    have : w ∈ (⊤ : Submodule L Ω[L⁄K]) := trivial
    rwa [htop, Submodule.mem_bot] at this
end

section
open Algebra in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityOfEqualTrdeg.injective_of_trdeg_eq {Λ A B : Type u} [CommRing Λ] [IsDomain Λ] [CommRing A] [IsDomain A] [CommRing B]
    [IsDomain B] [Algebra Λ A] [Algebra Λ B] (ψ : A →ₐ[Λ] B) (hΛ : Function.Injective (algebraMap Λ B))
    (d : ℕ) (hA : trdeg Λ A = d) (hB : trdeg Λ B = d) (s : Set B) (hs : s ⊆ Set.range ψ)
    (halg : ∀ b : B, IsAlgebraic (adjoin Λ s) b) : Function.Injective ψ := by
  have : Algebra.IsAlgebraic (adjoin Λ s) B := ⟨halg⟩
  have : FaithfulSMul Λ B := (faithfulSMul_iff_algebraMap_injective _ _).mpr hΛ
  obtain ⟨t, hts, ht⟩ := exists_isTranscendenceBasis_subset (R := Λ) s
  have hcard : Cardinal.mk t = d := by rw [ht.cardinalMk_eq_trdeg, hB]
  have : Finite t := Cardinal.lt_aleph0_iff_finite.mp (hcard ▸ Cardinal.natCast_lt_aleph0 (n := d))
  have hpre : ∀ i : t, ∃ a : A, ψ a = i := fun i => hs (hts i.2)
  choose y hy using hpre
  have hyv : ψ ∘ y = ((↑) : t → B) := funext hy
  have hind : AlgebraicIndependent Λ y := AlgebraicIndependent.of_comp ψ (hyv ▸ ht.1)
  have hyb : IsTranscendenceBasis Λ y :=
    hind.isTranscendenceBasis_of_trdeg_le_of_finite (by rw [hA, hcard])
  have : Algebra.IsAlgebraic (adjoin Λ (Set.range y)) A := hyb.isAlgebraic
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra hne
  have hmem : a ∈ RingHom.ker (ψ : A →+* B) := ha
  have hne' := Ideal.comap_ne_bot_of_algebraic_mem hne hmem (Algebra.IsAlgebraic.isAlgebraic (R := adjoin Λ (Set.range y)) a)
  apply hne'
  rw [eq_bot_iff]
  rintro ⟨c, hc⟩ hcker
  rw [Ideal.mem_bot]
  have hcker' : ψ c = 0 := hcker
  rw [Algebra.adjoin_range_eq_range_aeval] at hc
  obtain ⟨P, rfl⟩ := hc
  have hP : MvPolynomial.aeval ((↑) : t → B) P = 0 := by
    rw [← hyv, Function.comp_def, ← MvPolynomial.comp_aeval_apply]; exact hcker'
  have : P = 0 := ht.1 (by rw [hP, map_zero])
  subst this
  ext; simp
end

section
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityOfEqualTrdeg.exists_separable_polynomial {A' K L : Type u} [CommRing A'] [IsDomain A'] [Field K] [Field L] [Algebra A' K]
    [IsFractionRing A' K] [Algebra K L] [Algebra A' L] [IsScalarTower A' K L] [Algebra.IsSeparable K L]
    (x : L) : ∃ p : A'[X], p ≠ 0 ∧ aeval x p = 0 ∧ (p.map (algebraMap A' L)).Separable := by
  have hsep : (minpoly K x).Separable := Algebra.IsSeparable.isSeparable K x
  have hμ0 : minpoly K x ≠ 0 := minpoly.ne_zero (Algebra.IsSeparable.isSeparable K x).isIntegral
  obtain ⟨c, hcM, hc⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A') (minpoly K x)
  have hc0 : algebraMap A' K c ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hcM
  have hpK : (IsLocalization.integerNormalization (nonZeroDivisors A') (minpoly K x)).map
      (algebraMap A' K) = C (algebraMap A' K c) * minpoly K x := by
    rw [hc, Algebra.smul_def, Polynomial.algebraMap_apply]
  refine ⟨IsLocalization.integerNormalization (nonZeroDivisors A') (minpoly K x), ?_, ?_, ?_⟩
  · intro h
    rw [h, Polynomial.map_zero] at hpK
    exact mul_ne_zero (C_ne_zero.mpr hc0) hμ0 hpK.symm
  · rw [← Polynomial.aeval_map_algebraMap K, hpK, map_mul, minpoly.aeval, mul_zero]
  · rw [IsScalarTower.algebraMap_eq A' K L, ← Polynomial.map_map, hpK]
    apply Polynomial.Separable.map
    refine hsep.of_dvd ⟨C (algebraMap A' K c)⁻¹, ?_⟩
    rw [mul_comm (C _) (minpoly K x), mul_assoc, ← C_mul, mul_inv_cancel₀ hc0, C_1, mul_one]
end

section
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityOfEqualTrdeg.essFiniteType_fractionRing {Λ S' B : Type u} [CommRing Λ] [CommRing S'] [CommRing B] [IsDomain B]
    [Algebra Λ S'] [Algebra Λ B] [Algebra.FiniteType Λ S'] (β : S' →ₐ[Λ] B) (M : Submonoid S')
    (hMu : ∀ m ∈ M, IsUnit (β m)) (hMs : ∀ b : B, ∃ y : S', ∃ m ∈ M, β m * b = β y) :
    Algebra.EssFiniteType Λ (FractionRing B) := by
  classical
  obtain ⟨σ, hσ⟩ := (inferInstance : Algebra.FiniteType Λ S').out
  set ι : S' →ₐ[Λ] FractionRing B := (IsScalarTower.toAlgHom Λ B (FractionRing B)).comp β
  have hι : ∀ y, ι y ∈ Algebra.adjoin Λ ((σ.image ι : Finset _) : Set (FractionRing B)) := by
    intro y
    rw [Finset.coe_image, ← AlgHom.map_adjoin, hσ]
    exact ⟨y, trivial, rfl⟩
  have hinj : Function.Injective (algebraMap B (FractionRing B)) := IsFractionRing.injective B _
  rw [Algebra.essFiniteType_iff]
  refine ⟨σ.image ι, fun x => ?_⟩
  obtain ⟨a, c, hc, rfl⟩ := IsFractionRing.div_surjective (A := B) x
  obtain ⟨ya, ma, hma, ea⟩ := hMs a
  obtain ⟨yc, mc, hmc, ec⟩ := hMs c
  have hc0 : c ≠ 0 := nonZeroDivisors.ne_zero hc
  have hιy : ∀ y, ι y = algebraMap B (FractionRing B) (β y) := fun y => rfl
  have hne : β (yc * ma) ≠ 0 := by
    rw [map_mul, ← ec]
    exact mul_ne_zero (mul_ne_zero (hMu mc hmc).ne_zero hc0) (hMu ma hma).ne_zero
  refine ⟨ι (yc * ma), hι _, ?_, ?_⟩
  · rw [hιy, isUnit_iff_ne_zero]; exact (map_ne_zero_iff _ hinj).mpr hne
  · have hca : algebraMap B (FractionRing B) c ≠ 0 := (map_ne_zero_iff _ hinj).mpr hc0
    convert hι (ya * mc) using 1
    rw [hιy, hιy, map_mul, map_mul, map_mul, ← ec, ← ea]
    simp only [map_mul]
    field_simp
end
end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.chartKernelAndSeparabilityOfEqualTrdeg (p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityOfEqualTrdeg p := by
  intro Λ _ _ _ _ n d S S' B _ _ _ _ _ _ _ t t' Φ ts E β xp _ _ _ hFt' htt hdom hβE _ hΛ hloc hxp
    hspan htrA htrB
  have : IsDomain (S ⧸ Ideal.span {E}) := hdom
  set gR : S →+* B := β.toRingHom.comp Φ.toRingHom with hgR
  set g : S →ₐ[Λ] B := β.comp Φ with hg
  set A' : Subalgebra Λ B := Algebra.adjoin Λ (Set.range g) with hA'
  have hS'ft : Algebra.FiniteType Λ S' := by
    let _ : Algebra (MvPolynomial (Fin n) Λ) S' := (MvPolynomial.aeval (R := Λ) t').toRingHom.toAlgebra
    have hfin : Algebra.FiniteType (MvPolynomial (Fin n) Λ) S' := hFt'
    have : IsScalarTower Λ (MvPolynomial (Fin n) Λ) S' := .of_algebraMap_eq fun r =>
      ((MvPolynomial.aeval (R := Λ) t').commutes r).symm
    exact Algebra.FiniteType.trans (S := MvPolynomial (Fin n) Λ) inferInstance hfin
  obtain ⟨M, hMu, hMs, hMk⟩ := hloc
  have hess : Algebra.EssFiniteType Λ (FractionRing B) := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityOfEqualTrdeg.essFiniteType_fractionRing β M hMu hMs
  have hinjBL : Function.Injective (algebraMap B (FractionRing B)) := IsFractionRing.injective B _
  have : FaithfulSMul A' (FractionRing B) := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (by rw [IsScalarTower.algebraMap_eq A' B]; exact hinjBL.comp Subtype.val_injective)
  let _ : Algebra (FractionRing A') (FractionRing B) := FractionRing.liftAlgebra A' _
  have hu : ∀ i, algebraMap B (FractionRing B) (β (t i)) ∈
      (algebraMap (FractionRing A') (FractionRing B)).range := fun i =>
    ⟨algebraMap A' (FractionRing A') ⟨β (t i), Algebra.subset_adjoin ⟨ts i, by simp [hg, htt]⟩⟩, by
      rw [← IsScalarTower.algebraMap_apply A' (FractionRing A') (FractionRing B),
        IsScalarTower.algebraMap_apply A' B (FractionRing B)]; rfl⟩
  have hΩ : Subsingleton Ω[FractionRing B⁄FractionRing A'] :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityOfEqualTrdeg.subsingleton_kaehlerDifferential_of_span (Λ := Λ) (fun i => β (t i)) hu (β xp) hxp hspan
  have : Algebra.EssFiniteType (FractionRing A') (FractionRing B) := .of_comp Λ _ _
  have : Algebra.FormallyUnramified (FractionRing A') (FractionRing B) := ⟨hΩ⟩
  have : Algebra.IsSeparable (FractionRing A') (FractionRing B) :=
    Algebra.FormallyUnramified.isSeparable _ _
  have hpoly : ∀ b : B, ∃ q : A'[X], q ≠ 0 ∧ aeval b q = 0 ∧
      (q.map (algebraMap A' (FractionRing B))).Separable := by
    intro b
    obtain ⟨q, hq0, hqa, hqs⟩ :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityOfEqualTrdeg.exists_separable_polynomial (A' := A') (K := FractionRing A') (algebraMap B (FractionRing B) b)
    refine ⟨q, hq0, ?_, hqs⟩
    apply hinjBL
    rw [map_zero, ← Polynomial.aeval_algebraMap_apply]
    exact hqa
  have hEker : ∀ a ∈ Ideal.span {E}, g a = 0 := by
    intro a ha
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [map_mul]
    simp [hg, hβE]
  set ψ := Ideal.Quotient.liftₐ (Ideal.span {E}) g hEker with hψdef
  have hψ : ∀ s, ψ (Ideal.Quotient.mk _ s) = g s := fun s => rfl
  have hinjψ : Function.Injective ψ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityOfEqualTrdeg.injective_of_trdeg_eq ψ hΛ d htrA htrB (Set.range g) (by rintro _ ⟨s, rfl⟩; exact ⟨_, hψ s⟩)
      (fun b => by obtain ⟨q, hq0, hqa, _⟩ := hpoly b; exact ⟨q, hq0, hqa⟩)
  have part1 : ∀ s : S, β (Φ s) = 0 ↔ s ∈ Ideal.span {E} := by
    intro s
    constructor
    · intro h
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      apply hinjψ
      rw [hψ, map_zero]
      exact h
    · intro h
      exact hEker s h
  refine ⟨part1, fun b => ?_⟩
  obtain ⟨q, hq0, hqa, hqs⟩ := hpoly b
  have hP0 : q.map (algebraMap A' B) ≠ 0 :=
    (Polynomial.map_ne_zero_iff Subtype.val_injective).mpr hq0
  have hle : A' ≤ g.range := Algebra.adjoin_le (by rintro _ ⟨s, rfl⟩; exact ⟨s, rfl⟩)
  have hlift : q.map (algebraMap A' B) ∈ Polynomial.lifts gR := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro k
    rw [Polynomial.coeff_map]
    obtain ⟨s, hs⟩ := hle (q.coeff k).2
    exact ⟨s, hs⟩
  obtain ⟨f, hf, hfd⟩ := Polynomial.exists_degree_eq_of_mem_lifts hlift
  refine ⟨f, ?_, ?_, ?_⟩
  · intro hlc
    have h1 := hEker _ hlc
    have hnd : f.natDegree = (q.map (algebraMap A' B)).natDegree := natDegree_eq_of_degree_eq hfd
    have : (q.map (algebraMap A' B)).leadingCoeff = gR f.leadingCoeff := by
      rw [Polynomial.leadingCoeff, ← hnd, ← hf, Polynomial.coeff_map]
      rfl
    exact (Polynomial.leadingCoeff_ne_zero.mpr hP0) (this.trans h1)
  · rw [hf, Polynomial.eval_map_algebraMap]
    exact hqa
  · rw [← Polynomial.map_map, hf, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
    exact hqs
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityOfEqualTrdeg.KernelAndSeparability
