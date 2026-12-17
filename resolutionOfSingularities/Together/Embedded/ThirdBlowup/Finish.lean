import Mathlib
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Together.Embedded.Statement
import Together.Embedded.ELeaves
import Together.Embedded.Dilatation
import Together.Embedded.PLeaves.IdealAt
import Together.Embedded.PLeaves.Snc
import Together.Embedded.ThirdBlowup.Package
import Together.Embedded.ThirdBlowup.Stalks
import Together.Embedded.ThirdBlowup.ChartRing

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Together.Embedded.ThirdBlowup

open Desingularization

section Algebra

variable {A : Type u} [CommRing A] {m : ℕ}

theorem finish_dilatationFrac_mul (g : Fin m → A) (i₀ j : Fin m) :
    dilatationFrac g i₀ j * algebraMap A (affineBlowupAlgebra g i₀) (g i₀) =
      algebraMap A (affineBlowupAlgebra g i₀) (g j) :=
  chartFrac_mul_algebraMap g i₀ j

theorem finish_tcond_iff (g : Fin m → A) (i₀ : Fin m) (s : A) (N K : ℕ) (p : Ideal A) [p.IsPrime]
    (hgs : g i₀ = s ^ N) (hsp : s ∉ p) (hg : ∀ j, j ≠ i₀ → g j ∈ p)
    (hk : ∀ r ∈ p, s ^ K * r ∈ dilatationCenter g i₀) (hKN : K ≤ N)
    (P : Ideal (affineBlowupAlgebra g i₀)) [P.IsPrime] :
    ((∀ j, j ≠ i₀ → algebraMap A _ (g j) ∈ P) ∧ algebraMap A _ s ∉ P) ↔
      (dilatationIdeal g i₀ p ≤ P ∧ algebraMap A _ s ∉ P) := by
  have hspan := dilatationIdeal_eq_span g i₀ s N K p hgs hsp hg hk hKN
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    rw [hspan, Ideal.span_le]
    rintro _ ⟨j, hj, rfl⟩
    have hmul := finish_dilatationFrac_mul g i₀ j
    have hmem : dilatationFrac g i₀ j * algebraMap A _ (g i₀) ∈ P := hmul ▸ h1 j hj
    rcases Ideal.IsPrime.mem_or_mem ‹_› hmem with h | h
    · exact h
    · exfalso
      have hpow : algebraMap A (affineBlowupAlgebra g i₀) (g i₀) = algebraMap A _ s ^ N := by
        rw [← map_pow]; exact congrArg _ hgs
      rw [hpow] at h
      exact h2 (Ideal.IsPrime.mem_of_pow_mem ‹_› _ h)
  · rintro ⟨h1, h2⟩
    refine ⟨fun j hj => ?_, h2⟩
    rw [← finish_dilatationFrac_mul g i₀ j]
    apply Ideal.mul_mem_right
    apply h1
    rw [hspan]
    exact Ideal.subset_span ⟨j, hj, rfl⟩

theorem finish_dilatationIdeal_isPrime (g : Fin m → A) (i₀ : Fin m) (p : Ideal A) [hp : p.IsPrime]
    (hg₀ : g i₀ ∉ p) : (dilatationIdeal g i₀ p).IsPrime := by
  have hdisj : Disjoint ((Submonoid.powers (g i₀) : Submonoid A) : Set A) p := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ h
    exact hg₀ (hp.mem_of_pow_mem n h)
  have := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers (g i₀))
    (Localization.Away (g i₀)) p hp hdisj
  exact Ideal.comap_isPrime _ _

theorem finish_dilatationQuotientEquiv_mk (g : Fin m → A) (i₀ : Fin m) (p : Ideal A) [p.IsPrime]
    (hp : g i₀ ∉ p) (hg : ∀ j, j ≠ i₀ → g j ∈ p) (a : A) :
    dilatationQuotientEquiv g i₀ p hp hg (Ideal.Quotient.mk p a) =
      Ideal.Quotient.mk _ (algebraMap A (affineBlowupAlgebra g i₀) a) := rfl

theorem finish_exists_residue_map (g : Fin m → A) (i₀ : Fin m) (p : Ideal A) [p.IsPrime]
    (hp : g i₀ ∉ p) (hg : ∀ j, j ≠ i₀ → g j ∈ p) (q : Ideal A) [q.IsPrime]
    (Ow : Type u) [CommRing Ow] [Algebra A Ow] [IsLocalization.AtPrime Ow q]
    (q' : Ideal (affineBlowupAlgebra g i₀)) [q'.IsPrime]
    (hq' : q'.comap (algebraMap A (affineBlowupAlgebra g i₀)) = q)
    (hp'q' : dilatationIdeal g i₀ p ≤ q') :
    ∃ φ : Localization.AtPrime q' →+* Ow ⧸ p.map (algebraMap A Ow), Function.Surjective φ ∧
      RingHom.ker φ = (dilatationIdeal g i₀ p).map (algebraMap _ (Localization.AtPrime q')) ∧
      ∀ a, φ (algebraMap A (Localization.AtPrime q') a) = Ideal.Quotient.mk _ (algebraMap A Ow a) := by
  classical
  let e := dilatationQuotientEquiv g i₀ p hp hg
  let χ₀ : affineBlowupAlgebra g i₀ →+* Ow ⧸ p.map (algebraMap A Ow) :=
    (Ideal.quotientMap (p.map (algebraMap A Ow)) (algebraMap A Ow) Ideal.le_comap_map).comp
      (e.symm.toRingHom.comp (Ideal.Quotient.mk (dilatationIdeal g i₀ p)))
  have hχ₀ : ∀ a, χ₀ (algebraMap A (affineBlowupAlgebra g i₀) a) = Ideal.Quotient.mk _ (algebraMap A Ow a) := by
    intro a
    have : e.symm (Ideal.Quotient.mk (dilatationIdeal g i₀ p) (algebraMap A (affineBlowupAlgebra g i₀) a)) = Ideal.Quotient.mk p a := by
      rw [RingEquiv.symm_apply_eq]; rfl
    simp only [χ₀, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, this,
      Ideal.quotientMap_mk]
  have hsurj := dilatation_quotient_surjective g i₀ p hg
  have hcomap := comap_dilatationIdeal g i₀ p hp

  have hrep : ∀ c : affineBlowupAlgebra g i₀, ∃ a : A, c - algebraMap A (affineBlowupAlgebra g i₀) a ∈ dilatationIdeal g i₀ p := by
    intro c
    obtain ⟨a, ha⟩ := hsurj (Ideal.Quotient.mk (dilatationIdeal g i₀ p) c)
    refine ⟨a, ?_⟩
    rw [← Ideal.Quotient.eq]
    exact ha.symm
  have hχrep : ∀ c : affineBlowupAlgebra g i₀, ∀ a : A, c - algebraMap A (affineBlowupAlgebra g i₀) a ∈ dilatationIdeal g i₀ p →
      χ₀ c = Ideal.Quotient.mk _ (algebraMap A Ow a) := by
    intro c a h
    rw [← hχ₀]
    simp only [χ₀, RingHom.comp_apply]
    congr 2
    exact Ideal.Quotient.eq.mpr h
  have hunit : ∀ y : q'.primeCompl, IsUnit (χ₀ y) := by
    rintro ⟨c, hc⟩
    obtain ⟨a, ha⟩ := hrep c
    rw [hχrep c a ha]
    have haq : a ∉ q := by
      intro haq
      apply hc
      have h1 : algebraMap A (affineBlowupAlgebra g i₀) a ∈ q' := by rw [← hq'] at haq; exact haq
      have := q'.add_mem (hp'q' ha) h1
      simpa using this
    exact (IsLocalization.map_units Ow (⟨a, haq⟩ : q.primeCompl)).map _
  have hpq : p ≤ q := by
    rw [← hcomap, ← hq']
    exact Ideal.comap_mono hp'q'
  let φ : Localization.AtPrime q' →+* Ow ⧸ p.map (algebraMap A Ow) :=
    IsLocalization.lift (M := q'.primeCompl) (S := Localization.AtPrime q') hunit
  have hφ : ∀ c : affineBlowupAlgebra g i₀, φ (algebraMap _ (Localization.AtPrime q') c) = χ₀ c := by
    intro c
    exact IsLocalization.lift_eq hunit c
  have hφmk' : ∀ (c : affineBlowupAlgebra g i₀) (d : q'.primeCompl),
      φ (IsLocalization.mk' (Localization.AtPrime q') c d) * χ₀ d = χ₀ c := by
    intro c d
    rw [← hφ, ← map_mul, IsLocalization.mk'_spec, hφ]
  have hφA : ∀ a, φ (algebraMap A (Localization.AtPrime q') a) = Ideal.Quotient.mk _ (algebraMap A Ow a) := by
    intro a
    rw [IsScalarTower.algebraMap_apply A (affineBlowupAlgebra g i₀) (Localization.AtPrime q'), hφ, hχ₀]
  refine ⟨φ, ?_, ?_, hφA⟩
  · intro t
    obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective t
    obtain ⟨⟨a, ⟨b, hb⟩⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl o
    dsimp only
    have hb' : algebraMap A (affineBlowupAlgebra g i₀) b ∈ q'.primeCompl := by
      intro h
      apply hb
      rw [← hq']
      exact h
    refine ⟨IsLocalization.mk' (Localization.AtPrime q') (algebraMap A (affineBlowupAlgebra g i₀) a)
      ⟨_, hb'⟩, ?_⟩
    have h1 := hφmk' (algebraMap A (affineBlowupAlgebra g i₀) a) ⟨_, hb'⟩
    have hu : IsUnit (χ₀ (algebraMap A (affineBlowupAlgebra g i₀) b)) := hunit ⟨_, hb'⟩
    apply hu.mul_right_cancel
    rw [h1, hχ₀, hχ₀, ← map_mul]
    congr 1
    rw [IsLocalization.mk'_spec]
  · apply le_antisymm
    · intro x hx
      obtain ⟨⟨c, d⟩, rfl⟩ := IsLocalization.mk'_surjective q'.primeCompl x
      dsimp only at hx ⊢
      have h0 : χ₀ c = 0 := by
        have := hφmk' c d
        rw [RingHom.mem_ker.mp hx, zero_mul] at this
        exact this.symm
      obtain ⟨a, ha⟩ := hrep c
      rw [hχrep c a ha, Ideal.Quotient.eq_zero_iff_mem] at h0
      have hap : a ∈ p := by
        have hdisj : Disjoint (q.primeCompl : Set A) p := by
          rw [Set.disjoint_left]
          intro r hr hrp
          exact hr (hpq hrp)
        have hu := IsLocalization.under_map_of_isPrime_disjoint q.primeCompl Ow (I := p) ‹_› hdisj
        rw [← hu]
        exact h0
      have hcp : c ∈ dilatationIdeal g i₀ p := by
        have h1 : algebraMap A (affineBlowupAlgebra g i₀) a ∈ dilatationIdeal g i₀ p := by
          rw [← hcomap] at hap; exact hap
        have := (dilatationIdeal g i₀ p).add_mem ha h1
        simpa using this
      rw [IsLocalization.mk'_eq_mul_mk'_one]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hcp)
    · rw [Ideal.map_le_iff_le_comap]
      intro c hc
      rw [Ideal.mem_comap, RingHom.mem_ker, hφ]
      simp only [χ₀, RingHom.comp_apply]
      rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hc, map_zero, map_zero]

theorem finish_prod_monomial {S : Type u} [CommRing S] {e r r₀ : ℕ} (x : Fin e → S) (a : Fin e → ℕ)
    (b : Fin r → Fin e → ℕ) (ι : Fin r → Fin e) (b₀ : Fin r₀ → Fin e → ℕ) (s : S) (ε : Fin r → S)
    (ε₀ : Fin r₀ → S) (hs : ∃ v : Sˣ, s = v * ∏ i, x i ^ a i)
    (hε : ∀ l, ∃ v : Sˣ, ε l = v * (∏ i, x i ^ b l i) * x (ι l))
    (hε₀ : ∀ l, ∃ v : Sˣ, ε₀ l = v * ∏ i, x i ^ b₀ l i) :
    ∃ v : Sˣ, s * (∏ l, ε l) * (∏ l, ε₀ l) =
      v * ∏ i, x i ^ (a i + ∑ l, b l i + ∑ l, (if ι l = i then 1 else 0) + ∑ l, b₀ l i) := by
  classical
  obtain ⟨v₀, hv₀⟩ := hs
  choose v hv using hε
  choose v' hv' using hε₀
  refine ⟨v₀ * (∏ l, v l) * (∏ l, v' l), ?_⟩
  have h1 : ∀ l, x (ι l) = ∏ i, x i ^ (if ι l = i then 1 else 0) := by
    intro l
    simp only [pow_ite, pow_one, pow_zero]
    rw [Finset.prod_ite_eq]
    simp
  rw [hv₀, Finset.prod_congr rfl (fun l _ => hv l), Finset.prod_congr rfl (fun l _ => hv' l)]
  simp only [h1, Finset.prod_mul_distrib, Units.val_mul, Units.coe_prod]
  rw [Finset.prod_comm (s := Finset.univ) (t := Finset.univ) (f := fun l i => x i ^ b l i),
    Finset.prod_comm (s := Finset.univ) (t := Finset.univ) (f := fun l i => x i ^ (if ι l = i then 1 else 0)),
    Finset.prod_comm (s := Finset.univ) (t := Finset.univ) (f := fun l i => x i ^ b₀ l i)]
  simp only [Finset.prod_pow_eq_pow_sum, pow_add, Finset.prod_mul_distrib]
  ring

theorem finish_span_image_eq_of_units {S : Type u} [CommRing S] {n : ℕ} (f f' : Fin n → S) (u : Fin n → Sˣ)
    (hf : ∀ i, f' i = f i * u i) (T : Set (Fin n)) : Ideal.span (f' '' T) = Ideal.span (f '' T) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨i, hi, rfl⟩
    rw [hf]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, hi, rfl⟩)
  · rw [Ideal.span_le]
    rintro _ ⟨i, hi, rfl⟩
    have : f i = f' i * ↑(u i)⁻¹ := by rw [hf]; simp [mul_assoc]
    rw [SetLike.mem_coe, this]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, hi, rfl⟩)

theorem finish_span_prod_eq_of_units {S : Type u} [CommRing S] {n : ℕ} (f f' : Fin n → S) (u : Fin n → Sˣ)
    (hf : ∀ i, f' i = f i * u i) (T : Finset (Fin n)) :
    Ideal.span {∏ i ∈ T, f' i} = Ideal.span {∏ i ∈ T, f i} := by
  have : ∏ i ∈ T, f' i = (∏ i ∈ T, f i) * ↑(∏ i ∈ T, u i) := by
    rw [Finset.prod_congr rfl (fun i _ => hf i), Finset.prod_mul_distrib, Units.coe_prod]
  rw [this, Ideal.span_singleton_mul_right_unit (Units.isUnit _)]

end Algebra

theorem finish_mem_basicOpen_iff {Y : Scheme.{u}} (W : Y.affineOpens) (y : Y) (hy : y ∈ W.1) (b : Γ(Y, W.1)) :
    y ∈ Y.basicOpen b ↔ b ∉ (W.2.primeIdealOf ⟨y, hy⟩).asIdeal := by
  let _ := TopCat.Presheaf.algebra_section_stalk Y.presheaf (⟨y, hy⟩ : W.1)
  have := W.2.isLocalization_stalk ⟨y, hy⟩
  rw [Scheme.mem_basicOpen _ _ _ hy]
  exact IsLocalization.AtPrime.isUnit_to_map_iff (Y.presheaf.stalk y) _ b

theorem finish_primeIdealOf_fromSpec {Y : Scheme.{u}} (W : Y.affineOpens) (Q : PrimeSpectrum Γ(Y, W.1))
    (h : W.2.fromSpec.base Q ∈ W.1) : W.2.primeIdealOf ⟨W.2.fromSpec.base Q, h⟩ = Q := by
  have hW : IsAffineOpen W.1 := W.2
  have : IsOpenImmersion hW.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec hW
  apply hW.fromSpec.isOpenEmbedding.injective
  exact hW.fromSpec_primeIdealOf ⟨_, h⟩

theorem finish_fromSpec_mem {Y : Scheme.{u}} (W : Y.affineOpens) (Q : PrimeSpectrum Γ(Y, W.1)) :
    W.2.fromSpec.base Q ∈ W.1 := by
  have hW : IsAffineOpen W.1 := W.2
  have h := hW.range_fromSpec
  have h2 : hW.fromSpec.base Q ∈ Set.range hW.fromSpec.base := ⟨Q, rfl⟩
  rw [h] at h2
  exact h2

theorem finish_mem_support_iff {Y : Scheme.{u}} (J : Y.IdealSheafData) (U : Y.affineOpens) (y : Y) (hy : y ∈ U.1) :
    y ∈ (J.support : Set Y) ↔ J.ideal U ≤ (U.2.primeIdealOf ⟨y, hy⟩).asIdeal :=
  Scheme.IdealSheafData.mem_support_iff_ideal_le_primeIdealOf J U.2 hy

theorem finish_mem_closed_iff {Y Y' : Scheme.{u}} (f : Y ⟶ Y') (C : Closeds Y') (U : Y.affineOpens) (y : Y)
    (hy : y ∈ U.1) :
    f.base y ∈ (C : Set Y') ↔
      ((Scheme.IdealSheafData.vanishingIdeal C).comap f).ideal U ≤ (U.2.primeIdealOf ⟨y, hy⟩).asIdeal := by
  rw [← finish_mem_support_iff]
  change _ ↔ y ∈ ((Scheme.IdealSheafData.vanishingIdeal C).comap f).support
  rw [Scheme.IdealSheafData.mem_support_comap]
  change _ ↔ f.base y ∈ ((Scheme.IdealSheafData.vanishingIdeal C).support : Set Y')
  rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]

section Chart

variable {M M₂ M₃ : Scheme.{u}} {E X Z : Closeds M} {π : M₂ ⟶ M} {K H N : ℕ} {w : M₂}
  (pk : SectionPackage E X Z π K H N w) (p₃ : M₃ ⟶ M₂) (W : M₃.affineOpens) (hWU : W.1 ≤ p₃ ⁻¹ᵁ pk.U.1)
  (θ : Γ(M₃, W.1) ≃+* affineBlowupAlgebra pk.g pk.i₀)

noncomputable def finishQ (y : M₃) (hy : y ∈ W.1) : Ideal (affineBlowupAlgebra pk.g pk.i₀) :=
  Ideal.comap (θ.symm : affineBlowupAlgebra pk.g pk.i₀ →+* Γ(M₃, W.1)) (W.2.primeIdealOf ⟨y, hy⟩).asIdeal

instance finishQ_isPrime (y : M₃) (hy : y ∈ W.1) : (finishQ pk W θ y hy).IsPrime :=
  Ideal.comap_isPrime _ _

variable {pk p₃ W θ}

theorem finish_mem_finishQ_iff (y : M₃) (hy : y ∈ W.1) (c : affineBlowupAlgebra pk.g pk.i₀) :
    c ∈ finishQ pk W θ y hy ↔ θ.symm c ∈ (W.2.primeIdealOf ⟨y, hy⟩).asIdeal := Iff.rfl

theorem finish_primeIdealOf_image (y : M₃) (hy : y ∈ W.1) :
    (pk.U.2.primeIdealOf ⟨p₃.base y, hWU hy⟩).asIdeal =
      Ideal.comap (p₃.appLE pk.U.1 W.1 hWU).hom (W.2.primeIdealOf ⟨y, hy⟩).asIdeal := by
  rw [← IsAffineOpen.comap_primeIdealOf_appLE pk.U.1 pk.U.2 W.1 W.2 hWU hy]
  rfl

variable (hθ : ∀ a, θ ((p₃.appLE pk.U.1 W.1 hWU).hom a) = algebraMap _ _ a)
include hθ

theorem finish_mem_prime_iff (y : M₃) (hy : y ∈ W.1) (a : Γ(M₂, pk.U.1)) :
    a ∈ (pk.U.2.primeIdealOf ⟨p₃.base y, hWU hy⟩).asIdeal ↔
      algebraMap _ (affineBlowupAlgebra pk.g pk.i₀) a ∈ finishQ pk W θ y hy := by
  rw [finish_primeIdealOf_image hWU, finish_mem_finishQ_iff, ← hθ, RingEquiv.symm_apply_apply]
  rfl

theorem finish_mem_Z_iff (y : M₃) (hy : y ∈ W.1) :
    (p₃ ≫ π).base y ∈ (Z : Set M) ↔ algebraMap _ (affineBlowupAlgebra pk.g pk.i₀) pk.s ∈ finishQ pk W θ y hy := by
  rw [← finish_mem_prime_iff hWU hθ]
  change π.base (p₃.base y) ∈ (Z : Set M) ↔ _
  rw [finish_mem_closed_iff π Z pk.U _ (hWU hy), pk.hZ, Ideal.span_singleton_le_iff_mem]

theorem finish_mem_X_iff (y : M₃) (hy : y ∈ W.1) :
    (p₃ ≫ π).base y ∈ (X : Set M) ↔
      ∀ j, j ≠ pk.i₀ → algebraMap _ (affineBlowupAlgebra pk.g pk.i₀) (pk.g j) ∈ finishQ pk W θ y hy := by
  change π.base (p₃.base y) ∈ (X : Set M) ↔ _
  rw [finish_mem_closed_iff π X pk.U _ (hWU hy), pk.hX]
  change Ideal.span (pk.g '' {j | j ≠ pk.i₀}) ≤ _ ↔ _
  rw [Ideal.span_le]
  constructor
  · intro h j hj
    rw [← finish_mem_prime_iff hWU hθ]
    exact h ⟨j, hj, rfl⟩
  · rintro h _ ⟨j, hj, rfl⟩
    exact (finish_mem_prime_iff hWU hθ y hy _).mpr (h j hj)

theorem finish_mem_E_iff (y : M₃) (hy : y ∈ W.1) :
    (p₃ ≫ π).base y ∈ (E : Set M) ↔
      algebraMap _ (affineBlowupAlgebra pk.g pk.i₀) ((∏ l, pk.ε l) * (∏ l, pk.ε₀ l)) ∈ finishQ pk W θ y hy := by
  rw [← finish_mem_prime_iff hWU hθ]
  exact pk.hE _ (hWU hy)

theorem finish_mem_T_iff (hKN : K ≤ N) (y : M₃) (hy : y ∈ W.1) :
    y ∈ (p₃ ≫ π).base ⁻¹' ((X : Set M) \ (Z : Set M)) ↔
      (dilatationIdeal pk.g pk.i₀ pk.p ≤ finishQ pk W θ y hy ∧
        algebraMap _ (affineBlowupAlgebra pk.g pk.i₀) pk.s ∉ finishQ pk W θ y hy) := by
  have := pk.hp
  rw [← finish_tcond_iff pk.g pk.i₀ pk.s N K pk.p pk.hgs pk.hsp pk.hg pk.hk hKN,
    ← finish_mem_X_iff hWU hθ, ← finish_mem_Z_iff hWU hθ]
  rfl

theorem finish_mem_X₃_iff (hKN : K ≤ N) (y : M₃) (hy : y ∈ W.1) :
    y ∈ (strictTransformCloseds (p₃ ≫ π) X Z : Set M₃) ↔
      dilatationIdeal pk.g pk.i₀ pk.p ≤ finishQ pk W θ y hy := by
  have := pk.hp
  change y ∈ closure ((p₃ ≫ π).base ⁻¹' ((X : Set M) \ (Z : Set M))) ↔ _
  constructor
  · intro hyX
    by_contra hle
    obtain ⟨c, hc, hcQ⟩ := SetLike.not_le_iff_exists.mp hle
    have hb : y ∈ M₃.basicOpen (θ.symm c) := (finish_mem_basicOpen_iff W y hy _).mpr hcQ
    obtain ⟨t, htb, htT⟩ := mem_closure_iff.mp hyX _ (M₃.basicOpen (θ.symm c)).isOpen hb
    have htW : t ∈ W.1 := M₃.basicOpen_le _ htb
    have h1 := ((finish_mem_T_iff hWU hθ hKN t htW).mp htT).1 hc
    exact ((finish_mem_basicOpen_iff W t htW _).mp htb) h1
  · intro hle
    have hg₀ : pk.g pk.i₀ ∉ pk.p := by
      rw [pk.hgs]; exact fun h => pk.hsp (pk.hp.mem_of_pow_mem _ h)
    haveI := finish_dilatationIdeal_isPrime pk.g pk.i₀ pk.p hg₀
    have hW : IsAffineOpen W.1 := W.2
    let Q₀ : PrimeSpectrum Γ(M₃, W.1) :=
      ⟨Ideal.comap (θ : Γ(M₃, W.1) →+* affineBlowupAlgebra pk.g pk.i₀) (dilatationIdeal pk.g pk.i₀ pk.p),
        Ideal.comap_isPrime _ _⟩
    have hy₀W := finish_fromSpec_mem W Q₀
    have hP₀ : W.2.primeIdealOf ⟨W.2.fromSpec.base Q₀, hy₀W⟩ = Q₀ := finish_primeIdealOf_fromSpec W Q₀ hy₀W
    have hQ₀ : finishQ pk W θ (W.2.fromSpec.base Q₀) hy₀W = dilatationIdeal pk.g pk.i₀ pk.p := by
      ext c
      rw [finish_mem_finishQ_iff, hP₀]
      change θ (θ.symm c) ∈ dilatationIdeal pk.g pk.i₀ pk.p ↔ c ∈ dilatationIdeal pk.g pk.i₀ pk.p
      rw [RingEquiv.apply_symm_apply]
    have hsp' : algebraMap _ (affineBlowupAlgebra pk.g pk.i₀) pk.s ∉ dilatationIdeal pk.g pk.i₀ pk.p := by
      intro h
      apply pk.hsp
      rw [← comap_dilatationIdeal pk.g pk.i₀ pk.p hg₀]
      exact h
    have hy₀T : W.2.fromSpec.base Q₀ ∈ (p₃ ≫ π).base ⁻¹' ((X : Set M) \ (Z : Set M)) := by
      rw [finish_mem_T_iff hWU hθ hKN _ hy₀W, hQ₀]
      exact ⟨le_rfl, hsp'⟩
    have hspec : W.2.fromSpec.base Q₀ ⤳ y := by
      have h1 : Q₀ ≤ W.2.primeIdealOf ⟨y, hy⟩ := by
        rw [← PrimeSpectrum.asIdeal_le_asIdeal]
        intro b hb
        have h := hle hb
        have e : θ.symm ((θ : Γ(M₃, W.1) →+* affineBlowupAlgebra pk.g pk.i₀) b) = b := θ.symm_apply_apply b
        exact e ▸ h
      have h2 := (PrimeSpectrum.le_iff_specializes _ _).mp h1
      have h3 := h2.map W.2.fromSpec.base.hom.continuous
      have h4 : W.2.fromSpec.base (W.2.primeIdealOf ⟨y, hy⟩) = y := hW.fromSpec_primeIdealOf ⟨y, hy⟩
      rw [h4] at h3
      exact h3
    exact closure_mono (Set.singleton_subset_iff.mpr hy₀T) (specializes_iff_mem_closure.mp hspec)

omit hθ in
theorem finish_finishQ_fromSpec (Q : PrimeSpectrum Γ(M₃, W.1)) (c : affineBlowupAlgebra pk.g pk.i₀) :
    c ∈ finishQ pk W θ (W.2.fromSpec.base Q) (finish_fromSpec_mem W Q) ↔ θ.symm c ∈ Q.asIdeal := by
  rw [finish_mem_finishQ_iff, finish_primeIdealOf_fromSpec]

theorem finish_vanishing_X₃ (hKN : K ≤ N) :
    (Scheme.IdealSheafData.vanishingIdeal (strictTransformCloseds (p₃ ≫ π) X Z)).ideal W =
      Ideal.comap (θ : Γ(M₃, W.1) →+* affineBlowupAlgebra pk.g pk.i₀) (dilatationIdeal pk.g pk.i₀ pk.p) := by
  have := pk.hp
  have hg₀ : pk.g pk.i₀ ∉ pk.p := by
    rw [pk.hgs]; exact fun h => pk.hsp (pk.hp.mem_of_pow_mem _ h)
  haveI := finish_dilatationIdeal_isPrime pk.g pk.i₀ pk.p hg₀
  rw [Scheme.IdealSheafData.vanishingIdeal_ideal]
  have hset : W.2.fromSpec.base ⁻¹' (strictTransformCloseds (p₃ ≫ π) X Z : Set M₃) =
      PrimeSpectrum.zeroLocus
        (Ideal.comap (θ : Γ(M₃, W.1) →+* affineBlowupAlgebra pk.g pk.i₀) (dilatationIdeal pk.g pk.i₀ pk.p)) := by
    ext Q
    refine (finish_mem_X₃_iff hWU hθ hKN _ (finish_fromSpec_mem W Q)).trans ?_
    change _ ↔ ((Ideal.comap (θ : Γ(M₃, W.1) →+* affineBlowupAlgebra pk.g pk.i₀)
      (dilatationIdeal pk.g pk.i₀ pk.p) : Ideal _) : Set _) ⊆ (↑Q.asIdeal : Set Γ(M₃, W.1))
    rw [SetLike.coe_subset_coe]
    constructor
    · intro h b hb
      have h1 := (finish_finishQ_fromSpec Q _).mp (h hb)
      have e : θ.symm ((θ : Γ(M₃, W.1) →+* affineBlowupAlgebra pk.g pk.i₀) b) = b := θ.symm_apply_apply b
      exact e ▸ h1
    · intro h c hc
      apply (finish_finishQ_fromSpec Q c).mpr
      apply h
      show θ (θ.symm c) ∈ dilatationIdeal pk.g pk.i₀ pk.p
      rw [RingEquiv.apply_symm_apply]
      exact hc
  refine (congrArg PrimeSpectrum.vanishingIdeal hset).trans ?_
  rw [PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical]
  exact (Ideal.comap_isPrime _ _).radical

theorem finish_vanishing_boundary :
    (Scheme.IdealSheafData.vanishingIdeal (preimageCloseds (p₃ ≫ π) (Z ⊔ E))).ideal W =
      (Ideal.span {θ.symm (algebraMap _ (affineBlowupAlgebra pk.g pk.i₀)
        (pk.s * ((∏ l, pk.ε l) * (∏ l, pk.ε₀ l))))}).radical := by
  rw [Scheme.IdealSheafData.vanishingIdeal_ideal]
  have hset : W.2.fromSpec.base ⁻¹' (preimageCloseds (p₃ ≫ π) (Z ⊔ E) : Set M₃) =
      PrimeSpectrum.zeroLocus (Ideal.span {θ.symm (algebraMap _ (affineBlowupAlgebra pk.g pk.i₀)
        (pk.s * ((∏ l, pk.ε l) * (∏ l, pk.ε₀ l))))} : Set Γ(M₃, W.1)) := by
    ext Q
    have hQW := finish_fromSpec_mem W Q
    have key : θ.symm (algebraMap _ (affineBlowupAlgebra pk.g pk.i₀)
        (pk.s * ((∏ l, pk.ε l) * (∏ l, pk.ε₀ l)))) ∈ Q.asIdeal ↔
        ((p₃ ≫ π).base (W.2.fromSpec.base Q) ∈ (Z : Set M) ∨
          (p₃ ≫ π).base (W.2.fromSpec.base Q) ∈ (E : Set M)) := by
      refine (finish_finishQ_fromSpec Q _).symm.trans ?_
      rw [map_mul, Ideal.IsPrime.mul_mem_iff_mem_or_mem (finishQ_isPrime pk W θ _ _),
        ← finish_mem_Z_iff hWU hθ, ← finish_mem_E_iff hWU hθ]
    have hcoe : ((Z ⊔ E : Closeds M) : Set M) = (Z : Set M) ∪ (E : Set M) := TopologicalSpace.Closeds.coe_sup _ _
    show (p₃ ≫ π).base (W.2.fromSpec.base Q) ∈ ((Z ⊔ E : Closeds M) : Set M) ↔
      Ideal.span {θ.symm (algebraMap _ (affineBlowupAlgebra pk.g pk.i₀)
        (pk.s * ((∏ l, pk.ε l) * (∏ l, pk.ε₀ l))))} ≤ Q.asIdeal
    rw [hcoe]
    exact key.symm.trans (Ideal.span_singleton_le_iff_mem _).symm
  refine (congrArg PrimeSpectrum.vanishingIdeal hset).trans ?_
  rw [PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical]

end Chart

theorem finish_ideal_eq_of_map_eq {S T : Type u} [CommRing S] [CommRing T] (Φ : S ≃+* T) {I J : Ideal S}
    (h : I.map Φ.toRingHom = J.map Φ.toRingHom) : I = J := by
  rw [RingEquiv.toRingHom_eq_coe] at h
  rw [← Ideal.map_of_equiv (I := I) Φ, h, Ideal.map_of_equiv]

theorem finish_map_radical_span_equiv {S T : Type u} [CommRing S] [CommRing T] (θ : S ≃+* T) (t : T) :
    (Ideal.span {θ.symm t}).radical.map (θ : S →+* T) = (Ideal.span {t}).radical := by
  rw [Ideal.map_comap_of_equiv, Ideal.comap_radical, ← Ideal.map_comap_of_equiv, Ideal.map_span,
    Set.image_singleton]
  simp

theorem finish_boundary_value {A A' L : Type u} [CommRing A] [CommRing A'] [CommRing L] [Algebra A A']
    [Algebra A' L] [Algebra A L] [IsScalarTower A A' L] {r r₀ : ℕ} (s : A) (ε : Fin r → A) (ε₀ : Fin r₀ → A)
    (m : L) (v : Lˣ)
    (h : algebraMap A L s * (∏ l, algebraMap A L (ε l)) * (∏ l, algebraMap A L (ε₀ l)) = v * m) :
    algebraMap A' L (algebraMap A A' (s * ((∏ l, ε l) * (∏ l, ε₀ l)))) = v * m := by
  rw [← IsScalarTower.algebraMap_apply, map_mul, map_mul, map_prod, map_prod, ← mul_assoc, h]

theorem finish_monomial_append {L : Type u} [CommRing L] {e k : ℕ} (x' : Fin e → L) (y : Fin k → L)
    (c : Fin e → ℕ) : (∏ i, x' i ^ c i) = ∏ i, (Fin.append x' y) i ^ (Fin.append c (fun _ => 0) : Fin (e + k) → ℕ) i := by
  rw [Fin.prod_univ_add]
  simp [Fin.append_left, Fin.append_right]

theorem finish_boundary_generic {B A' L Oz : Type u} [CommRing B] [CommRing A'] [CommRing L] [CommRing Oz]
    [Algebra A' L] (M' : Submonoid A') [IsLocalization M' L] (θ : B ≃+* A') (germ : B →+* Oz) (Φ : Oz ≃+* L)
    (hcomp : Φ.toRingHom.comp germ = (algebraMap A' L).comp (θ : B →+* A')) (t : A') (m : L) (v : Lˣ)
    (ht : algebraMap A' L t = v * m) :
    ((Ideal.span {θ.symm t}).radical.map germ).map Φ.toRingHom = (Ideal.span {m}).radical := by
  rw [Ideal.map_map, hcomp, ← Ideal.map_map, finish_map_radical_span_equiv θ t,
    IsLocalization.map_radical M' L, Ideal.map_span, Set.image_singleton, ht,
    Ideal.span_singleton_mul_left_unit v.isUnit]

theorem finish_map_span_prod {S T : Type u} [CommRing S] [CommRing T] (Φ : S ≃+* T) {n : ℕ} (g : Fin n → S)
    (h : Fin n → T) (hg : ∀ i, Φ.toRingHom (g i) = h i) (s : Finset (Fin n)) :
    (Ideal.span {∏ i ∈ s, g i}).map Φ.toRingHom = Ideal.span {∏ i ∈ s, h i} := by
  rw [Ideal.map_span, Set.image_singleton, map_prod]
  simp only [hg]

theorem finish_map_span_image {S T : Type u} [CommRing S] [CommRing T] (Φ : S ≃+* T) {n : ℕ} (g : Fin n → S)
    (h : Fin n → T) (hg : ∀ i, Φ.toRingHom (g i) = h i) (t : Set (Fin n)) :
    (Ideal.span (g '' t)).map Φ.toRingHom = Ideal.span (h '' t) := by
  rw [Ideal.map_span, ← Set.image_comp]
  congr 2
  exact funext hg

set_option maxHeartbeats 800000 in
theorem finish_main {M M₂ M₃ : Scheme.{u}} (E X Z : Closeds M) (π : M₂ ⟶ M) [IsLocallyNoetherian M₂]
    [IsLocallyNoetherian M₃] (K H N : ℕ) (hN : K + H < N) (w : M₂) (pk : SectionPackage E X Z π K H N w)
    (p₃ : M₃ ⟶ M₂) (z : M₃) (hzw : p₃.base z = w)
    (hz : z ∈ (strictTransformCloseds (p₃ ≫ π) X Z : Set M₃)) (hzZ : (p₃ ≫ π).base z ∈ (Z : Set M))
    (W : M₃.affineOpens) (hzW : z ∈ W.1) (hWU : W.1 ≤ p₃ ⁻¹ᵁ pk.U.1)
    (θ : Γ(M₃, W.1) ≃+* affineBlowupAlgebra pk.g pk.i₀)
    (hθ : ∀ a, θ ((p₃.appLE pk.U.1 W.1 hWU).hom a) = algebraMap _ _ a) :
    GoodAt (preimageCloseds (p₃ ≫ π) (Z ⊔ E)) (strictTransformCloseds (p₃ ≫ π) X Z) z := by
  classical
  subst hzw
  have hKN : K ≤ N := by omega
  have := pk.hp
  have hg₀ : pk.g pk.i₀ ∉ pk.p := by
    rw [pk.hgs]; exact fun h => pk.hsp (pk.hp.mem_of_pow_mem _ h)
  haveI := finish_dilatationIdeal_isPrime pk.g pk.i₀ pk.p hg₀
  haveI : IsNoetherianRing Γ(M₂, pk.U.1) := IsLocallyNoetherian.component_noetherian pk.U

  have hpq' : dilatationIdeal pk.g pk.i₀ pk.p ≤ finishQ pk W θ z hzW :=
    (finish_mem_X₃_iff hWU hθ hKN z hzW).mp hz
  have hsq' : algebraMap _ (affineBlowupAlgebra pk.g pk.i₀) pk.s ∈ finishQ pk W θ z hzW :=
    (finish_mem_Z_iff hWU hθ z hzW).mp hzZ
  have hq'A : (finishQ pk W θ z hzW).comap (algebraMap Γ(M₂, pk.U.1) (affineBlowupAlgebra pk.g pk.i₀)) =
      (pk.U.2.primeIdealOf ⟨p₃.base z, pk.hw⟩).asIdeal := by
    ext a
    rw [Ideal.mem_comap, ← finish_mem_prime_iff hWU hθ z hzW]
  have hnq : ∀ a, a ∉ (pk.U.2.primeIdealOf ⟨p₃.base z, pk.hw⟩).asIdeal →
      algebraMap Γ(M₂, pk.U.1) (affineBlowupAlgebra pk.g pk.i₀) a ∉ finishQ pk W θ z hzW := by
    intro a ha h
    apply ha
    rw [← hq'A]
    exact h

  let _ := TopCat.Presheaf.algebra_section_stalk M₂.presheaf (⟨p₃.base z, pk.hw⟩ : pk.U.1)
  haveI hlocw := pk.U.2.isLocalization_stalk ⟨p₃.base z, pk.hw⟩
  obtain ⟨φ, hφs, hφk, hφA⟩ := finish_exists_residue_map pk.g pk.i₀ pk.p hg₀ pk.hg
    (pk.U.2.primeIdealOf ⟨p₃.base z, pk.hw⟩).asIdeal (M₂.presheaf.stalk (p₃.base z))
    (finishQ pk W θ z hzW) hq'A hpq'
  obtain ⟨hlocB, hxB⟩ := pk.hx
  have hP' : idealAt (Scheme.IdealSheafData.vanishingIdeal (strictTransformCloseds π X Z)) (p₃.base z) =
      pk.p.map (algebraMap Γ(M₂, pk.U.1) (M₂.presheaf.stalk (p₃.base z))) := pk.hP
  let eP := Ideal.quotEquivOfEq hP'
  let φ' := eP.symm.toRingHom.comp φ
  have hφ's : Function.Surjective φ' := eP.symm.surjective.comp hφs
  have hφ'k : RingHom.ker φ' = (dilatationIdeal pk.g pk.i₀ pk.p).map
      (algebraMap (affineBlowupAlgebra pk.g pk.i₀) (Localization.AtPrime (finishQ pk W θ z hzW))) := by
    rw [← hφk]
    ext t
    simp only [φ', RingHom.mem_ker, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    exact map_eq_zero_iff _ eP.symm.injective
  have hx' : IsRegularSystemOfParameters _ pk.e
      (fun i => φ' (algebraMap Γ(M₂, pk.U.1) (Localization.AtPrime (finishQ pk W θ z hzW)) (pk.x i))) := by
    convert hxB using 2 with i
    simp only [φ', RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, hφA]
    rfl
  obtain ⟨x', hx'p, hx'ι, hreg, hrsop, ⟨v₀, hv₀⟩, hεv, hε₀v⟩ :=
    dilatation_local pk.g pk.i₀ pk.s N K H pk.p pk.Y pk.hgs pk.hsp pk.hg pk.hk pk.hY pk.ht hN pk.hYp
      (finishQ pk W θ z hzW) hpq' hsq' _ φ' hφ's hφ'k pk.x hx' pk.a pk.u₀ pk.d₀ (hnq _ pk.hu₀)
      (hnq _ pk.hd₀) pk.hsx H (by omega) pk.ε pk.b pk.ι pk.hι pk.hιa pk.hb pk.uε pk.dε
      (fun l => hnq _ (pk.huε l)) (fun l => hnq _ (pk.hdε l)) pk.hε pk.ε₀ pk.b₀ pk.hb₀ pk.uε₀ pk.dε₀
      (fun l => hnq _ (pk.huε₀ l)) (fun l => hnq _ (pk.hdε₀ l)) pk.hε₀
  haveI := hreg

  have hHsub : Submonoid.map (θ : Γ(M₃, W.1) →+* affineBlowupAlgebra pk.g pk.i₀)
      (W.2.primeIdealOf ⟨z, hzW⟩).asIdeal.primeCompl = (finishQ pk W θ z hzW).primeCompl := by
    ext c
    constructor
    · rintro ⟨b, hb, rfl⟩
      change θ b ∉ finishQ pk W θ z hzW
      rw [finish_mem_finishQ_iff, RingEquiv.symm_apply_apply]
      exact hb
    · intro hc
      exact ⟨θ.symm c, hc, θ.apply_symm_apply c⟩
  let _ := TopCat.Presheaf.algebra_section_stalk M₃.presheaf (⟨z, hzW⟩ : W.1)
  haveI hlocz := W.2.isLocalization_stalk ⟨z, hzW⟩
  let Φ : M₃.presheaf.stalk z ≃+* Localization.AtPrime (finishQ pk W θ z hzW) :=
    IsLocalization.ringEquivOfRingEquiv (M₃.presheaf.stalk z) (Localization.AtPrime (finishQ pk W θ z hzW)) θ hHsub
  have hΦ : ∀ b, Φ (M₃.presheaf.germ W.1 z hzW b) =
      algebraMap _ (Localization.AtPrime (finishQ pk W θ z hzW)) (θ b) := fun b =>
    IsLocalization.ringEquivOfRingEquiv_eq _ _

  let yfr : Fin pk.Y.card → Localization.AtPrime (finishQ pk W θ z hzW) := fun j =>
    algebraMap _ (Localization.AtPrime (finishQ pk W θ z hzW))
      (dilatationFrac pk.g pk.i₀ (pk.Y.orderEmbOfFin rfl j))
  let zz : Fin (pk.e + pk.Y.card) → Localization.AtPrime (finishQ pk W θ z hzW) := Fin.append x' yfr
  choose cd hcd using fun i => IsLocalization.mk'_surjective (finishQ pk W θ z hzW).primeCompl
    (S := Localization.AtPrime (finishQ pk W θ z hzW)) (zz i)
  let f : Fin (pk.e + pk.Y.card) → Γ(M₃, W.1) := fun i => θ.symm (cd i).1
  let u : Fin (pk.e + pk.Y.card) → (Localization.AtPrime (finishQ pk W θ z hzW))ˣ := fun i =>
    (IsLocalization.map_units (Localization.AtPrime (finishQ pk W θ z hzW)) (cd i).2).unit
  have hfz : ∀ i, Φ (M₃.presheaf.germ W.1 z hzW (f i)) = zz i * u i := by
    intro i
    rw [hΦ, RingEquiv.apply_symm_apply, ← hcd i]
    simp only [u, IsUnit.unit_spec]
    rw [IsLocalization.mk'_spec]
  have hf : IsRegularSystemOfParameters (M₃.presheaf.stalk z) (pk.e + pk.Y.card)
      (fun i => M₃.presheaf.germ W.1 z hzW (f i)) := by
    have h1 := snc_isRegularSystemOfParameters_mul_units u hrsop
    have h2 := snc_isRegularSystemOfParameters_map_ringEquiv Φ.symm h1
    have heq : (fun i => Φ.symm (zz i * u i)) = fun i => M₃.presheaf.germ W.1 z hzW (f i) :=
      funext fun i => (congrArg Φ.symm (hfz i)).symm.trans (Φ.symm_apply_apply _)
    exact heq ▸ h2
  have hcomp : Φ.toRingHom.comp (M₃.presheaf.germ W.1 z hzW).hom =
      (algebraMap (affineBlowupAlgebra pk.g pk.i₀) (Localization.AtPrime (finishQ pk W θ z hzW))).comp
        (θ : Γ(M₃, W.1) →+* affineBlowupAlgebra pk.g pk.i₀) := RingHom.ext hΦ

  let T : Finset (Fin (pk.e + pk.Y.card)) := Finset.univ.image (Fin.natAdd pk.e)
  have hTset : zz '' (T : Set (Fin (pk.e + pk.Y.card))) =
      (fun j => algebraMap _ (Localization.AtPrime (finishQ pk W θ z hzW)) (dilatationFrac pk.g pk.i₀ j)) ''
        (pk.Y : Set (Fin pk.m)) := by
    ext t
    simp only [T, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      refine ⟨pk.Y.orderEmbOfFin rfl j, Finset.orderEmbOfFin_mem _ _ _, ?_⟩
      simp only [zz, Fin.append_right, yfr]
    · rintro ⟨j, hj, rfl⟩
      have hjr : j ∈ Set.range (pk.Y.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact hj
      obtain ⟨k, hk⟩ := hjr
      refine ⟨_, ⟨k, rfl⟩, ?_⟩
      simp only [zz, Fin.append_right, yfr, hk]
  have hXL : (idealAt (Scheme.IdealSheafData.vanishingIdeal (strictTransformCloseds (p₃ ≫ π) X Z)) z).map
      Φ.toRingHom = Ideal.span (zz '' (T : Set (Fin (pk.e + pk.Y.card)))) := by
    have e1 := idealAt_eq_map_germ (Scheme.IdealSheafData.vanishingIdeal (strictTransformCloseds (p₃ ≫ π) X Z))
      W z hzW
    have e2 := finish_vanishing_X₃ hWU hθ hKN
    have e3 := map_dilatationIdeal_atPrime pk.g pk.i₀ pk.s N K H pk.p pk.Y pk.hgs pk.hsp pk.hg pk.hk pk.hY pk.ht hN
        (finishQ pk W θ z hzW) hpq' hsq'
    calc _ = ((Ideal.comap (θ : Γ(M₃, W.1) →+* affineBlowupAlgebra pk.g pk.i₀)
            (dilatationIdeal pk.g pk.i₀ pk.p)).map (M₃.presheaf.germ W.1 z hzW).hom).map Φ.toRingHom := by
          rw [e1, e2]
      _ = (Ideal.comap (θ : Γ(M₃, W.1) →+* affineBlowupAlgebra pk.g pk.i₀)
            (dilatationIdeal pk.g pk.i₀ pk.p)).map (Φ.toRingHom.comp (M₃.presheaf.germ W.1 z hzW).hom) :=
          Ideal.map_map _ _
      _ = (Ideal.comap (θ : Γ(M₃, W.1) →+* affineBlowupAlgebra pk.g pk.i₀)
            (dilatationIdeal pk.g pk.i₀ pk.p)).map ((algebraMap (affineBlowupAlgebra pk.g pk.i₀) (Localization.AtPrime (finishQ pk W θ z hzW))).comp
              (θ : Γ(M₃, W.1) →+* affineBlowupAlgebra pk.g pk.i₀)) := by rw [hcomp]
      _ = ((Ideal.comap (θ : Γ(M₃, W.1) →+* affineBlowupAlgebra pk.g pk.i₀)
            (dilatationIdeal pk.g pk.i₀ pk.p)).map (θ : Γ(M₃, W.1) →+* affineBlowupAlgebra pk.g pk.i₀)).map
              (algebraMap (affineBlowupAlgebra pk.g pk.i₀) (Localization.AtPrime (finishQ pk W θ z hzW))) := (Ideal.map_map _ _).symm
      _ = (dilatationIdeal pk.g pk.i₀ pk.p).map (algebraMap (affineBlowupAlgebra pk.g pk.i₀) (Localization.AtPrime (finishQ pk W θ z hzW))) := by
          rw [Ideal.map_comap_of_surjective (θ : Γ(M₃, W.1) →+* affineBlowupAlgebra pk.g pk.i₀) θ.surjective
            (dilatationIdeal pk.g pk.i₀ pk.p)]
      _ = _ := e3.trans (by rw [hTset])

  let c : Fin pk.e → ℕ := fun i => pk.a i + ∑ l, pk.b l i + ∑ l, (if pk.ι l = i then 1 else 0) + ∑ l, pk.b₀ l i
  let c' : Fin (pk.e + pk.Y.card) → ℕ := Fin.append c (fun _ => 0)
  let S : Finset (Fin (pk.e + pk.Y.card)) := Finset.univ.filter (fun i => c' i ≠ 0)
  obtain ⟨vm, hvm⟩ := finish_prod_monomial x' pk.a pk.b pk.ι pk.b₀
    (algebraMap Γ(M₂, pk.U.1) (Localization.AtPrime (finishQ pk W θ z hzW)) pk.s)
    (fun l => algebraMap Γ(M₂, pk.U.1) (Localization.AtPrime (finishQ pk W θ z hzW)) (pk.ε l))
    (fun l => algebraMap Γ(M₂, pk.U.1) (Localization.AtPrime (finishQ pk W θ z hzW)) (pk.ε₀ l))
    ⟨v₀, hv₀⟩ hεv hε₀v
  have hmono : (∏ i, x' i ^ c i) = ∏ i, zz i ^ c' i := finish_monomial_append x' yfr c
  have hBL : (idealAt (Scheme.IdealSheafData.vanishingIdeal (preimageCloseds (p₃ ≫ π) (Z ⊔ E))) z).map
      Φ.toRingHom = Ideal.span {∏ i ∈ S, zz i} := by
    have e1 := idealAt_eq_map_germ (Scheme.IdealSheafData.vanishingIdeal (preimageCloseds (p₃ ≫ π) (Z ⊔ E)))
      W z hzW
    have e2 := finish_vanishing_boundary (π := π) (E := E) (X := X) (Z := Z) hWU hθ
    have e6 : algebraMap (affineBlowupAlgebra pk.g pk.i₀) (Localization.AtPrime (finishQ pk W θ z hzW))
        (algebraMap Γ(M₂, pk.U.1) (affineBlowupAlgebra pk.g pk.i₀) (pk.s * ((∏ l, pk.ε l) * (∏ l, pk.ε₀ l)))) =
        vm * ∏ i, zz i ^ c' i := by
      rw [← hmono]
      exact finish_boundary_value pk.s pk.ε pk.ε₀ _ vm hvm
    rw [e1, e2, finish_boundary_generic (finishQ pk W θ z hzW).primeCompl θ _ Φ hcomp _ _ vm e6]
    exact radical_span_prod_pow_eq_span_prod zz hrsop c'
  have hST : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro i hiS hiT
    simp only [T, Finset.mem_image, Finset.mem_univ, true_and] at hiT
    obtain ⟨j, rfl⟩ := hiT
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, c', Fin.append_right] at hiS
    exact hiS rfl
  have hΦf : ∀ i, Φ.toRingHom (M₃.presheaf.germ W.1 z hzW (f i)) = zz i * u i := hfz
  have hE : idealAt (Scheme.IdealSheafData.vanishingIdeal (preimageCloseds (p₃ ≫ π) (Z ⊔ E))) z =
      Ideal.span {∏ i ∈ S, M₃.presheaf.germ W.1 z hzW (f i)} := by
    apply finish_ideal_eq_of_map_eq Φ
    rw [hBL, finish_map_span_prod Φ _ _ hΦf S]
    exact (finish_span_prod_eq_of_units zz (fun i => zz i * u i) u (fun i => rfl) S).symm
  have hX : idealAt (Scheme.IdealSheafData.vanishingIdeal (strictTransformCloseds (p₃ ≫ π) X Z)) z =
      Ideal.span ((fun i => M₃.presheaf.germ W.1 z hzW (f i)) '' (T : Set (Fin (pk.e + pk.Y.card)))) := by
    apply finish_ideal_eq_of_map_eq Φ
    rw [hXL, finish_map_span_image Φ _ _ hΦf]
    exact (finish_span_image_eq_of_units zz (fun i => zz i * u i) u (fun i => rfl) _).symm
  exact goodAt_of_idealAt W hzW f S T hST hf hE hX

theorem goodAt_of_chart {M M₂ M₃ : Scheme.{u}} (E X Z : Closeds M) (π : M₂ ⟶ M) [IsLocallyNoetherian M₂]
    [IsLocallyNoetherian M₃] (K H N : ℕ) (hN : K + H < N) (w : M₂) (pk : SectionPackage E X Z π K H N w)
    (p₃ : M₃ ⟶ M₂) (z : M₃) (hzw : p₃.base z = w)
    (hz : z ∈ (strictTransformCloseds (p₃ ≫ π) X Z : Set M₃)) (hzZ : (p₃ ≫ π).base z ∈ (Z : Set M))
    (W : M₃.affineOpens) (hzW : z ∈ W.1) (hWU : W.1 ≤ p₃ ⁻¹ᵁ pk.U.1)
    (θ : Γ(M₃, W.1) ≃+* affineBlowupAlgebra pk.g pk.i₀)
    (hθ : ∀ a, θ ((p₃.appLE pk.U.1 W.1 hWU).hom a) = algebraMap _ _ a) :
    GoodAt (preimageCloseds (p₃ ≫ π) (Z ⊔ E)) (strictTransformCloseds (p₃ ≫ π) X Z) z :=
  finish_main E X Z π K H N hN w pk p₃ z hzw hz hzZ W hzW hWU θ hθ

end Together.Embedded.ThirdBlowup
