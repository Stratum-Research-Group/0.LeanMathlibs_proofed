import Foliation.AllRanks.Global.FieldCriterion.UnramifiedRigidityDecompositionRing
import Foliation.AllRanks.Global.Stages.IntegrallyClosedSubalgebra

noncomputable section
universe u
namespace Foliation.AllRanks.Global.FieldCriterion
open Compat.Torification Classical Polynomial
variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def subalgebraValOfLE {C S : Subalgebra k E} (h : C ≤ S) :
    letI : Algebra C S := (Subalgebra.inclusion h).toRingHom.toAlgebra
    S →ₐ[C] E :=
  letI : Algebra C S := (Subalgebra.inclusion h).toRingHom.toAlgebra
  { S.val.toRingHom with commutes' := fun _ => rfl }

theorem exists_integral_pow_mul_of_isEtaleOver {C S : Subalgebra k E} (h : Stages.IsEtaleOver C S) (Q : Ideal S) (hQ : Q.IsPrime) :
    ∃ r ∈ S, r ∉ Stages.idealSet Q ∧ IsIntegral C r ∧ ∀ x ∈ S, ∃ m : ℕ, IsIntegral C (r ^ m * x) := by
  obtain ⟨hCS, he⟩ := h
  letI : Algebra C S := (Subalgebra.inclusion hCS).toRingHom.toAlgebra
  have : Algebra.Etale C S := he
  have : Q.IsPrime := hQ
  have hZ := Algebra.ZariskisMainProperty.of_finiteType (R := C) Q
  obtain ⟨r, hrQ, hint, hall⟩ := Algebra.zariskisMainProperty_iff.1 hZ
  refine ⟨(r : E), r.2, ?_, ?_, ?_⟩
  · rintro ⟨y, hy, hyr⟩
    exact hrQ (by rwa [show r = y from Subtype.ext hyr.symm])
  · exact hint.map (subalgebraValOfLE hCS)
  · intro x hx
    obtain ⟨m, hm⟩ := hall ⟨x, hx⟩
    have h' := hm.map (subalgebraValOfLE hCS)
    rw [_root_.map_mul, _root_.map_pow] at h'
    exact ⟨m, h'⟩

theorem isIntegral_of_subalgebra_le {C B : Subalgebra k E} (h : C ≤ B) {x : E} (hx : IsIntegral C x) : IsIntegral B x := by
  letI : Algebra C B := (Subalgebra.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower C B E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact hx.tower_top

theorem isIntegral_trans_subalgebra {A C : Subalgebra k E} (h : A ≤ C) (hC : ∀ c ∈ C, IsIntegral A c) {x : E}
    (hx : IsIntegral C x) : IsIntegral A x := by
  letI : Algebra A C := (Subalgebra.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower A C E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let φ : C →ₐ[A] E := { C.val.toRingHom with commutes' := fun _ => rfl }
  haveI : Algebra.IsIntegral A C :=
    ⟨fun c => (isIntegral_algHom_iff φ Subtype.val_injective).1 (hC c.1 c.2)⟩
  exact isIntegral_trans (R := A) (A := C) x hx

theorem exists_prime_over_of_integral {B R : Subalgebra k E} (hBR : B ≤ R) (hint : ∀ y ∈ R, IsIntegral B y) (Q : Ideal B)
    (hQ : Q.IsPrime) : ∃ P : Ideal R, P.IsPrime ∧ Stages.idealSet P ∩ (B : Set E) = Stages.idealSet Q := by
  letI : Algebra B R := (Subalgebra.inclusion hBR).toRingHom.toAlgebra
  let φ : R →ₐ[B] E := { R.val.toRingHom with commutes' := fun _ => rfl }
  haveI : Algebra.IsIntegral B R :=
    ⟨fun y => (isIntegral_algHom_iff φ Subtype.val_injective).1 (hint y.1 y.2)⟩
  haveI := hQ
  obtain ⟨P, -, hP, hPc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral Q (⊥ : Ideal R) (by
    intro x hx
    rw [Ideal.mem_comap, Ideal.mem_bot] at hx
    have : x = 0 := Subtype.ext (show (x : E) = 0 from congrArg Subtype.val hx)
    rw [this]; exact Q.zero_mem)
  refine ⟨P, hP, ?_⟩
  ext y
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hyB⟩
    refine ⟨⟨z.1, hyB⟩, ?_, rfl⟩
    rw [SetLike.mem_coe, ← hPc, Ideal.mem_comap]
    exact hz
  · rintro ⟨z, hz, rfl⟩
    refine ⟨⟨⟨z.1, hBR z.2⟩, ?_, rfl⟩, z.2⟩
    rw [SetLike.mem_coe, ← hPc, Ideal.mem_comap] at hz
    exact hz

theorem exists_prime_awayE_over {B : Subalgebra k E} {g : E} (hg : g ∈ B) (Q : Ideal B) (hQ : Q.IsPrime)
    (hgQ : g ∉ Stages.idealSet Q) :
    ∃ Q' : Ideal (Stages.awayE B g), Q'.IsPrime ∧ Stages.idealSet Q' ∩ (B : Set E) = Stages.idealSet Q := by
  have hg0 : g ≠ 0 := by rintro rfl; exact hgQ ⟨0, Q.zero_mem, rfl⟩
  letI : Algebra B (Stages.awayE B g) := (Subalgebra.inclusion (Stages.subalgebra_le_awayE B g)).toRingHom.toAlgebra
  haveI := Stages.awayE_isLocalization_away B g hg hg0
  have hdisj : Disjoint (Submonoid.powers (⟨g, hg⟩ : B) : Set B) (Q : Set B) := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hn
    exact hgQ ⟨⟨g, hg⟩, hQ.mem_of_pow_mem n hn, rfl⟩
  refine ⟨Q.map (algebraMap B (Stages.awayE B g)),
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers (⟨g, hg⟩ : B)) _ Q hQ hdisj, ?_⟩
  have hc := IsLocalization.under_map_of_isPrime_disjoint (M := Submonoid.powers (⟨g, hg⟩ : B))
    (S := Stages.awayE B g) hQ hdisj
  ext y
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hyB⟩
    refine ⟨⟨z.1, hyB⟩, ?_, rfl⟩
    have : (⟨z.1, hyB⟩ : B) ∈ (Q.map (algebraMap B (Stages.awayE B g))).under B := hz
    rw [hc] at this; exact this
  · rintro ⟨z, hz, rfl⟩
    refine ⟨⟨⟨z.1, Stages.subalgebra_le_awayE B g z.2⟩, ?_, rfl⟩, z.2⟩
    rw [SetLike.mem_coe, ← hc] at hz
    exact hz

theorem exists_const_sub_mem_idealSet_of_isIntegral [IsAlgClosed k] {A R : Subalgebra k E} (hAR : A ≤ R) {P : Ideal R} (hP : P.IsPrime)
    (hres : ∀ a ∈ A, ∃ c : k, a - algebraMap k E c ∈ Stages.idealSet P) {y : E} (hy : y ∈ R)
    (hint : IsIntegral A y) : ∃ c : k, y - algebraMap k E c ∈ Stages.idealSet P := by
  haveI := hP
  haveI hD : IsDomain (R ⧸ P) := Ideal.Quotient.isDomain P
  haveI : Nontrivial (R ⧸ P) := hD.toNontrivial
  let π : R →+* R ⧸ P := Ideal.Quotient.mk P
  let ι : k →+* R ⧸ P := (algebraMap k (R ⧸ P))
  have hι : Function.Injective ι := ι.injective
  have key : ∀ x : E, ∀ hx : x ∈ R, ∀ c : k, x - algebraMap k E c ∈ Stages.idealSet P → π ⟨x, hx⟩ = ι c := by
    intro x hx c h
    obtain ⟨h1, h2⟩ := mem_idealSet_iff_exists_mem_ideal.1 h
    have : (⟨x, hx⟩ : R) - algebraMap k R c ∈ P := by
      have e : (⟨x, hx⟩ : R) - algebraMap k R c = ⟨x - algebraMap k E c, h1⟩ := Subtype.ext rfl
      rw [e]; exact h2
    have h3 : π ((⟨x, hx⟩ : R) - algebraMap k R c) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 this
    rw [_root_.map_sub, sub_eq_zero] at h3
    rw [h3]
    exact Ideal.Quotient.mk_algebraMap k P c
  let φ : A → k := fun a => (hres a.1 a.2).choose
  have hφ : ∀ a : A, π ⟨a, hAR a.2⟩ = ι (φ a) := fun a => key _ _ _ (hres a.1 a.2).choose_spec
  let ψ : A →+* k :=
    { toFun := φ
      map_one' := hι (by rw [← hφ, _root_.map_one]; rfl)
      map_mul' := fun a b => hι (by rw [_root_.map_mul, ← hφ, ← hφ, ← hφ, ← _root_.map_mul]; rfl)
      map_zero' := hι (by rw [← hφ, _root_.map_zero]; rfl)
      map_add' := fun a b => hι (by rw [RingHom.map_add, ← hφ, ← hφ, ← hφ, ← RingHom.map_add]; rfl) }
  have hcomp : ι.comp ψ = π.comp (Subalgebra.inclusion hAR).toRingHom := by
    ext a; exact (hφ a).symm
  obtain ⟨p, hpm, hpy⟩ := hint
  let yR : R := ⟨y, hy⟩
  have h0 : p.eval₂ (Subalgebra.inclusion hAR).toRingHom yR = 0 := by
    apply Subtype.val_injective
    have := Polynomial.hom_eval₂ p (Subalgebra.inclusion hAR).toRingHom R.val.toRingHom yR
    exact this.trans hpy
  have h1 : (p.map ψ).eval₂ ι (π yR) = 0 := by
    rw [Polynomial.eval₂_map, hcomp, ← Polynomial.hom_eval₂, h0, _root_.map_zero]
  have hq : (p.map ψ).Monic := hpm.map ψ
  have hs := (IsAlgClosed.splits (p.map ψ)).eq_prod_roots_of_monic hq
  rw [hs, Polynomial.eval₂_multiset_prod, Multiset.prod_eq_zero_iff] at h1
  obtain ⟨z, hz, hz0⟩ := Multiset.mem_map.1 h1
  obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hz
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, sub_eq_zero] at hz0
  refine ⟨c, mem_idealSet_iff_exists_mem_ideal.2 ⟨R.sub_mem hy (R.algebraMap_mem c), ?_⟩⟩
  have : π (yR - algebraMap k R c) = 0 := by
    rw [_root_.map_sub, hz0, sub_eq_zero]
    exact (Ideal.Quotient.mk_algebraMap k P c).symm
  exact (Ideal.Quotient.eq_zero_iff_mem).1 this

end Foliation.AllRanks.Global.FieldCriterion
