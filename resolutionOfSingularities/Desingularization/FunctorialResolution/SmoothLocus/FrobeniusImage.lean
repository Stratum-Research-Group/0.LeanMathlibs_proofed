import Desingularization.FunctorialResolution.SetupOverBase.StepConditions
universe u

namespace Desingularization.FunctorialResolution.SmoothLocus

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.SetupOverBase

noncomputable abbrev quotientBaseChangeMap {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] (I : Ideal A) :
    A ⧸ I →+* B ⧸ I.map (algebraMap A B) :=
  Ideal.quotientMap (I.map (algebraMap A B)) (algebraMap A B) Ideal.le_comap_map

lemma quotientBaseChangeMap_mk {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] (I : Ideal A) (a : A) :
    quotientBaseChangeMap (B := B) I (Ideal.Quotient.mk I a) = Ideal.Quotient.mk _ (algebraMap A B a) :=
  Ideal.quotientMap_mk

theorem quotient_isLocalization_away {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] (g : A)
    [IsLocalization.Away g B] (I : Ideal A) (hI : I.IsPrime) (hg : g ∉ I) :
    @IsLocalization.Away _ _ (Ideal.Quotient.mk I g) (B ⧸ I.map (algebraMap A B)) _
      (quotientBaseChangeMap (B := B) I).toAlgebra := by
  letI := (quotientBaseChangeMap (B := B) I).toAlgebra
  have hdis : Disjoint ((Submonoid.powers g : Submonoid A) : Set A) I :=
    (Ideal.disjoint_powers_iff_notMem_of_isPrime g).mpr hg
  have hcom := IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers g) B hI hdis
  refine ⟨⟨?_, ?_, ?_⟩⟩
  · rintro ⟨y, n, rfl⟩
    change IsUnit (quotientBaseChangeMap (B := B) I (Ideal.Quotient.mk I g ^ n))
    rw [map_pow, quotientBaseChangeMap_mk]
    exact ((IsLocalization.Away.algebraMap_isUnit g).map (Ideal.Quotient.mk _)).pow n
  · intro z
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨⟨x, s, n, rfl⟩, h⟩ := IsLocalization.surj (Submonoid.powers g) b
    refine ⟨⟨Ideal.Quotient.mk I x, ⟨Ideal.Quotient.mk I g ^ n, n, rfl⟩⟩, ?_⟩
    change _ * quotientBaseChangeMap (B := B) I (Ideal.Quotient.mk I g ^ n) = quotientBaseChangeMap (B := B) I (Ideal.Quotient.mk I x)
    rw [map_pow, quotientBaseChangeMap_mk, quotientBaseChangeMap_mk, ← map_pow, ← map_pow, ← map_mul]
    exact congrArg _ h
  · intro x y hxy
    refine ⟨1, ?_⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    change quotientBaseChangeMap (B := B) I (Ideal.Quotient.mk I x) = quotientBaseChangeMap (B := B) I (Ideal.Quotient.mk I y) at hxy
    rw [quotientBaseChangeMap_mk, quotientBaseChangeMap_mk, Ideal.Quotient.eq, ← map_sub] at hxy
    have : x - y ∈ (I.map (algebraMap A B)).under A := hxy
    rw [hcom] at this
    simp only [OneMemClass.coe_one, one_mul]
    exact Ideal.Quotient.eq.mpr this

theorem exists_eq_pow_of_mem_frobeniusImage (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] {A : Type u}
    [CommRing A] [Algebra k A] (I : Ideal A) (hI : I ≠ ⊤) (e : ℕ) (c : A ⧸ I) (hc : c ∈ powerSubalgebra k I (p ^ e)) :
    ∃ b : A, c = Ideal.Quotient.mk I b ^ (p ^ e) := by
  haveI : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  haveI : CharP (A ⧸ I) p := charP_of_injective_algebraMap (algebraMap k (A ⧸ I)).injective p
  haveI : ExpChar (A ⧸ I) p := ExpChar.prime (Fact.out)
  haveI : ExpChar k p := ExpChar.prime (Fact.out)
  induction hc using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨y, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨b, rfl⟩
  | algebraMap r =>
    refine ⟨algebraMap k A ((iterateFrobeniusEquiv k p e).symm r), ?_⟩
    rw [← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_apply, ← map_pow]
    congr 1
    have := (iterateFrobeniusEquiv k p e).apply_symm_apply r
    rw [iterateFrobeniusEquiv_apply] at this
    exact this.symm
  | add x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, by rw [map_add, add_pow_char_pow]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a * b, by rw [map_mul, mul_pow]⟩

theorem frobeniusImageLocalizes : FrobeniusImageLocalizes.{u} := by
  intro k _ _ p _ _ B B' _ _ _ _ _ _ IS hIS e σ hσ f hf _ IS' hIS' ι hι
  subst hIS'
  have hq : p ^ e ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hIS0 := hIS
  letI : Algebra (B ⧸ IS) (B' ⧸ IS.map (algebraMap B B')) := (quotientBaseChangeMap (B := B') IS).toAlgebra
  have hloc := quotient_isLocalization_away (B := B') (σ f) IS hIS hf
  have hfD : Ideal.Quotient.mk IS (σ f) = (f : B ⧸ IS) := hσ f
  have hne : IS.map (algebraMap B B') ≠ ⊤ := by
    intro h
    have hcom := IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers (σ f)) B' hIS
      ((Ideal.disjoint_powers_iff_notMem_of_isPrime (σ f)).mpr hf)
    rw [h] at hcom
    exact hIS.ne_top (by rw [← hcom]; rfl)
  have hιφ : ∀ c : powerSubalgebra k IS (p ^ e), ((ι c : powerSubalgebra k _ (p ^ e)) : B' ⧸ IS.map (algebraMap B B')) =
      quotientBaseChangeMap (B := B') IS (c : B ⧸ IS) := by
    intro c
    obtain ⟨b, hb⟩ := _root_.Desingularization.FunctorialResolution.SmoothLocus.exists_eq_pow_of_mem_frobeniusImage k p IS hIS.ne_top e c c.2
    have hc : c = ⟨_, pow_mem_frobeniusPowerSubalgebra k IS (p ^ e) b⟩ := Subtype.ext hb
    rw [hc, hι b, map_pow, map_pow, quotientBaseChangeMap_mk]
  have hne0 : Ideal.Quotient.mk IS (σ f) ≠ 0 := by
    rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  have hinj : Function.Injective (quotientBaseChangeMap (B := B') IS) :=
    IsLocalization.injective (M := Submonoid.powers (Ideal.Quotient.mk IS (σ f)))
      (B' ⧸ IS.map (algebraMap B B')) (powers_le_nonZeroDivisors_of_noZeroDivisors hne0)
  letI := ι.toRingHom.toAlgebra
  refine ⟨⟨?_, ?_, ?_⟩⟩
  · rintro ⟨y, n, rfl⟩
    change IsUnit (ι (f ^ n))
    rw [map_pow]
    apply IsUnit.pow
    obtain ⟨y0, hy0⟩ := _root_.Desingularization.FunctorialResolution.SmoothLocus.exists_eq_pow_of_mem_frobeniusImage k p IS hIS.ne_top e f f.2
    have hu : IsUnit (quotientBaseChangeMap (B := B') IS (f : B ⧸ IS)) := by
      rw [← hfD]
      exact IsLocalization.map_units (B' ⧸ IS.map (algebraMap B B'))
        (⟨Ideal.Quotient.mk IS (σ f), 1, pow_one _⟩ : Submonoid.powers (Ideal.Quotient.mk IS (σ f)))
    rw [hy0, map_pow, quotientBaseChangeMap_mk] at hu
    have hw1 := (isUnit_pow_iff hq).mp hu
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (↑hw1.unit⁻¹ : B' ⧸ IS.map (algebraMap B B'))
    refine isUnit_iff_exists_inv.mpr ⟨⟨_, pow_mem_frobeniusPowerSubalgebra k _ (p ^ e) z⟩, Subtype.ext ?_⟩
    simp only [MulMemClass.coe_mul, OneMemClass.coe_one]
    rw [hιφ, hy0, map_pow, quotientBaseChangeMap_mk, hz, ← mul_pow, IsUnit.mul_val_inv, one_pow]
  · intro z
    obtain ⟨b', hb'⟩ := _root_.Desingularization.FunctorialResolution.SmoothLocus.exists_eq_pow_of_mem_frobeniusImage k p (IS.map (algebraMap B B')) hne e z z.2
    obtain ⟨⟨x, s, n, rfl⟩, h⟩ := IsLocalization.surj (Submonoid.powers (Ideal.Quotient.mk IS (σ f)))
      (Ideal.Quotient.mk (IS.map (algebraMap B B')) b')
    obtain ⟨x0, rfl⟩ := Ideal.Quotient.mk_surjective x
    change _ * quotientBaseChangeMap (B := B') IS (Ideal.Quotient.mk IS (σ f) ^ n) = quotientBaseChangeMap (B := B') IS _ at h
    refine ⟨⟨⟨_, pow_mem_frobeniusPowerSubalgebra k IS (p ^ e) x0⟩, ⟨f ^ (n * p ^ e), n * p ^ e, rfl⟩⟩, Subtype.ext ?_⟩
    change ((z * ι (f ^ (n * p ^ e)) : powerSubalgebra k _ (p ^ e)) : B' ⧸ IS.map (algebraMap B B')) =
      ((ι ⟨_, pow_mem_frobeniusPowerSubalgebra k IS (p ^ e) x0⟩ : powerSubalgebra k _ (p ^ e)) : B' ⧸ IS.map (algebraMap B B'))
    rw [MulMemClass.coe_mul, hιφ, hιφ, hb', SubmonoidClass.coe_pow, ← hfD]
    show _ = quotientBaseChangeMap (B := B') IS (Ideal.Quotient.mk IS x0 ^ p ^ e)
    rw [map_pow (quotientBaseChangeMap (B := B') IS) (Ideal.Quotient.mk IS x0), ← h, mul_pow,
      ← map_pow (quotientBaseChangeMap (B := B') IS) (Ideal.Quotient.mk IS (σ f) ^ n), ← pow_mul]
  · intro x y hxy
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul]
    apply Subtype.ext
    apply hinj
    rw [← hιφ, ← hιφ]
    exact congrArg Subtype.val hxy

end Desingularization.FunctorialResolution.SmoothLocus
