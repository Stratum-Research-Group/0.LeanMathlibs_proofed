import Desingularization.LogResolution.StableChartRefinement.PresentedFunctions
import Desingularization.HenselianFunctions.HenselianFunctionAxioms
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HenselClosureProperties
import Desingularization.LogResolution.ThickLocalUniformization.PresentedFunctionComposition
open MvPolynomial Filter Topology
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
namespace IsPresentedFunction
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties

theorem RingEquivTransfer.of_ringEquiv {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S) (h : IsFFiniteField R) : IsFFiniteField S := by
  classical
  obtain ⟨h1, h2, s, hs⟩ := h
  have hc : ringChar S = ringChar R := by
    haveI := ringChar.charP R
    haveI : CharP S (ringChar R) := charP_of_injective_ringHom (f := (e : R →+* S)) e.injective _
    exact ringChar.eq S _
  refine ⟨MulEquiv.isField h1 e.symm.toMulEquiv, hc ▸ h2, s.image e, fun c => ?_⟩
  obtain ⟨f, hf⟩ := hs (e.symm c)
  refine ⟨fun i => e (f (e.symm i)), ?_⟩
  rw [Finset.sum_image (fun _ _ _ _ h => e.injective h), hc]
  simp only [RingEquiv.symm_apply_apply]
  rw [← e.apply_symm_apply c, hf, map_sum]
  simp

variable {A : Type u} [CommRing A] {F : Type u} [NormedField F] {g : Subring A} {I : Ideal A}

theorem isGround_map_iff {B : Type u} [CommRing B] (φ : A →+* B) (hφ : Function.Injective φ) :
    IsGround (g.map φ) ↔ IsGround g :=
  ⟨RingEquivTransfer.of_ringEquiv (g.equivMapOfInjective φ hφ).symm, RingEquivTransfer.of_ringEquiv (g.equivMapOfInjective φ hφ)⟩

theorem iff_overGroundField_of_isGround (h : IsGround g) {f : (A →+* F) → F} {a : A} :
    IsPresentedFunctionWithResidue g I f a ↔ (letI : Field g := h.1.toField; HenselianFunctions.IsPresentedFunctionWithResidue g I f a) := by
  unfold IsPresentedFunctionWithResidue; rw [dif_pos h]

theorem iff_isHenselianFunctionWithResidue_of_not_isGround (h : ¬ IsGround g) {f : (A →+* F) → F} {a : A} : IsPresentedFunctionWithResidue g I f a ↔ Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue I f a := by
  unfold IsPresentedFunctionWithResidue; rw [dif_neg h]

theorem overField_of_isHenselianFunctionWithResidue (κ : Type u) [Field κ] [Algebra κ A] {f : (A →+* F) → F} {a : A} (hf : Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue I f a) :
    HenselianFunctions.IsPresentedFunctionWithResidue κ I f a := by
  classical
  obtain ⟨p, z, hz, hfz⟩ := hf
  let P : HenselianFunctions.ImplicitPresentation κ I :=
    { m := p.m, r := 0, n := fun l => l.elim0, arg := fun l => l.elim0, φ := fun l => l.elim0
      G := fun j => rename Sum.inl (p.G j), y₀ := p.y₀, harg := fun l => l.elim0
      hG := fun j => by simpa [aeval_rename] using p.hG j
      hJ := by
        obtain ⟨u, hu⟩ := p.hJ
        refine ⟨u, ?_⟩
        convert hu using 4
        ext j a
        simp [Desingularization.HenselianFunctions.jacobian, pderiv_rename Sum.inl_injective, aeval_rename] }
  refine ⟨P, rename Sum.inl z, by simpa [P, aeval_rename] using hz, fun π hπ y hy => ?_⟩
  rw [hfz π hπ y ⟨fun j => by simpa [P, eval₂_rename] using hy.1 j, hy.2⟩]
  simp [P, eval₂_rename]

theorem of_isHenselianFunctionWithResidue {f : (A →+* F) → F} {a : A} (hf : Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue I f a) : IsPresentedFunctionWithResidue g I f a := by
  by_cases h : IsGround g
  · letI : Field g := h.1.toField
    exact (iff_overGroundField_of_isGround h).2 (overField_of_isHenselianFunctionWithResidue g hf)
  · exact (iff_isHenselianFunctionWithResidue_of_not_isGround h).2 hf

theorem of_overField_of_range_le_ground {κ : Type u} [Field κ] [Algebra κ A] (h : IsGround g) (hr : ∀ c, algebraMap κ A c ∈ g)
    {f : (A →+* F) → F} {a : A} (hf : HenselianFunctions.IsPresentedFunctionWithResidue κ I f a) : IsPresentedFunctionWithResidue g I f a := by
  letI : Field g := h.1.toField
  exact (iff_overGroundField_of_isGround h).2 (Desingularization.LogResolution.ThickLocalUniformization.henselValues.isPresentedFunctionWithResidue_comp (κ' := g) ((algebraMap κ A).codRestrict g hr) (RingHom.id A) (fun _ => rfl)
    (fun _ ha => ha) hf)

theorem overField_of_ground_le_range (κ : Type u) [Field κ] [Algebra κ A] (hr : ∀ x ∈ g, ∃ c, algebraMap κ A c = x)
    {f : (A →+* F) → F} {a : A} (hf : IsPresentedFunctionWithResidue g I f a) : HenselianFunctions.IsPresentedFunctionWithResidue κ I f a := by
  by_cases h : IsGround g
  swap
  · exact overField_of_isHenselianFunctionWithResidue κ ((iff_isHenselianFunctionWithResidue_of_not_isGround h).1 hf)
  letI : Field g := h.1.toField
  haveI : Nontrivial A := g.subtype_injective.nontrivial
  have hinj : Function.Injective (algebraMap κ A) := (algebraMap κ A).injective
  let e := ((⊤ : Subring κ).equivMapOfInjective (algebraMap κ A) hinj)
  let e' : g →+* κ := (⊤ : Subring κ).subtype.comp ((e.symm : _ →+* _).comp (Subring.inclusion (S := g)
    (T := (⊤ : Subring κ).map (algebraMap κ A)) fun x hx => by
      obtain ⟨c, hc⟩ := hr x hx
      exact ⟨c, trivial, hc⟩))
  refine Desingularization.LogResolution.ThickLocalUniformization.henselValues.isPresentedFunctionWithResidue_comp (κ := g) e' (RingHom.id A) (fun c => ?_) (fun _ ha => ha) ((iff_overGroundField_of_isGround h).1 hf)
  have := congrArg Subtype.val (e.apply_symm_apply ⟨c, by obtain ⟨d, hd⟩ := hr c c.2; exact ⟨d, trivial, hd⟩⟩)
  exact this.symm

theorem const (a : A) : IsPresentedFunctionWithResidue g I (fun π : A →+* F => π a) a := of_isHenselianFunctionWithResidue (Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_apply a)

theorem add {f f' : (A →+* F) → F} {a b : A} (hf : IsPresentedFunctionWithResidue g I f a) (hg : IsPresentedFunctionWithResidue g I f' b) :
    IsPresentedFunctionWithResidue g I (fun π => f π + f' π) (a + b) := by
  by_cases h : IsGround g
  swap
  · exact (iff_isHenselianFunctionWithResidue_of_not_isGround h).2 (Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_add ((iff_isHenselianFunctionWithResidue_of_not_isGround h).1 hf) ((iff_isHenselianFunctionWithResidue_of_not_isGround h).1 hg))
  letI : Field g := h.1.toField
  obtain ⟨P', zf, zg, h1, h2, h3⟩ := HenselianFunctions.RingOperations.exists_implicitPresentation_of_pair ((iff_overGroundField_of_isGround h).1 hf) ((iff_overGroundField_of_isGround h).1 hg)
  refine (iff_overGroundField_of_isGround h).2 ⟨P', zf + zg, ?_, fun π hπ y hy => ?_⟩
  · rw [map_add]; convert I.add_mem h1 h2 using 1; ring
  · show f π + f' π = _; rw [(h3 π hπ y hy).1, (h3 π hπ y hy).2, eval₂_add]

theorem mul {f f' : (A →+* F) → F} {a b : A} (hf : IsPresentedFunctionWithResidue g I f a) (hg : IsPresentedFunctionWithResidue g I f' b) :
    IsPresentedFunctionWithResidue g I (fun π => f π * f' π) (a * b) := by
  by_cases h : IsGround g
  swap
  · exact (iff_isHenselianFunctionWithResidue_of_not_isGround h).2 (Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_mul ((iff_isHenselianFunctionWithResidue_of_not_isGround h).1 hf) ((iff_isHenselianFunctionWithResidue_of_not_isGround h).1 hg))
  letI : Field g := h.1.toField
  obtain ⟨P', zf, zg, h1, h2, h3⟩ := HenselianFunctions.RingOperations.exists_implicitPresentation_of_pair ((iff_overGroundField_of_isGround h).1 hf) ((iff_overGroundField_of_isGround h).1 hg)
  refine (iff_overGroundField_of_isGround h).2 ⟨P', zf * zg, ?_, fun π hπ y hy => ?_⟩
  · rw [map_mul]
    convert I.add_mem (I.mul_mem_right (aeval (Sum.elim P'.y₀ fun l => algebraMap g A (P'.φ l 0)) zg) h1)
      (I.mul_mem_left a h2) using 1
    ring
  · show f π * f' π = _; rw [(h3 π hπ y hy).1, (h3 π hπ y hy).2, eval₂_mul]

theorem neg {f : (A →+* F) → F} {a : A} (hf : IsPresentedFunctionWithResidue g I f a) : IsPresentedFunctionWithResidue g I (fun π => - f π) (- a) := by
  by_cases h : IsGround g
  · letI : Field g := h.1.toField
    exact (iff_overGroundField_of_isGround h).2 (HenselianFunctions.RingOperations.isPresentedFunctionWithResidue_neg ((iff_overGroundField_of_isGround h).1 hf))
  · exact (iff_isHenselianFunctionWithResidue_of_not_isGround h).2 (Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_neg ((iff_isHenselianFunctionWithResidue_of_not_isGround h).1 hf))

theorem of_sub_mem {f : (A →+* F) → F} {a b : A} (hf : IsPresentedFunctionWithResidue g I f a) (hab : a - b ∈ I) : IsPresentedFunctionWithResidue g I f b := by
  by_cases h : IsGround g
  · letI : Field g := h.1.toField
    exact (iff_overGroundField_of_isGround h).2 (HenselianFunctions.RingOperations.isPresentedFunctionWithResidue_of_sub_mem ((iff_overGroundField_of_isGround h).1 hf) hab)
  · exact (iff_isHenselianFunctionWithResidue_of_not_isGround h).2 (Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_of_sub_mem ((iff_isHenselianFunctionWithResidue_of_not_isGround h).1 hf) hab)

theorem congr {f f' : (A →+* F) → F} {a : A} (hf : IsPresentedFunctionWithResidue g I f a) (h' : ∀ π, Desingularization.HenselianFunctions.IsAdmissible I π → f' π = f π) :
    IsPresentedFunctionWithResidue g I f' a := by
  by_cases h : IsGround g
  · letI : Field g := h.1.toField
    exact (iff_overGroundField_of_isGround h).2 (HenselianFunctions.RingOperations.isPresentedFunctionWithResidue_congr ((iff_overGroundField_of_isGround h).1 hf) h')
  · exact (iff_isHenselianFunctionWithResidue_of_not_isGround h).2 (Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_congr ((iff_isHenselianFunctionWithResidue_of_not_isGround h).1 hf) h')

theorem inv {f : (A →+* F) → F} {a u : A} (hf : IsPresentedFunctionWithResidue g I f a) (hu : u * a - 1 ∈ I) :
    IsPresentedFunctionWithResidue g I (fun π => (f π)⁻¹) u := by
  by_cases h : IsGround g
  · letI : Field g := h.1.toField
    exact (iff_overGroundField_of_isGround h).2 (HenselianFunctions.RingOperations.isPresentedFunctionWithResidue_inv ((iff_overGroundField_of_isGround h).1 hf) hu)
  · exact (iff_isHenselianFunctionWithResidue_of_not_isGround h).2 (Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_inv ((iff_isHenselianFunctionWithResidue_of_not_isGround h).1 hf) hu)

theorem eval₂ {B : Type u} [CommRing B] (T : (A →+* F) → (B →+* F)) (τ : B →+* A ⧸ I)
    (hT : ∀ b a, Ideal.Quotient.mk I a = τ b → IsPresentedFunctionWithResidue g I (fun π => T π b) a)
    {σ : Type*} (y : (A →+* F) → σ → F) (y₀ : σ → A) (hy : ∀ l, IsPresentedFunctionWithResidue g I (fun π => y π l) (y₀ l))
    (P : MvPolynomial σ B) (a : A)
    (ha : Ideal.Quotient.mk I a = MvPolynomial.eval₂ τ (fun l => Ideal.Quotient.mk I (y₀ l)) P) :
    IsPresentedFunctionWithResidue g I (fun π => MvPolynomial.eval₂ (T π) (y π) P) a := by
  induction P using MvPolynomial.induction_on generalizing a with
  | C b =>
    simp only [eval₂_C] at ha ⊢
    exact hT b a ha
  | add p q hp hq =>
    obtain ⟨a₁, h₁⟩ := Ideal.Quotient.mk_surjective (MvPolynomial.eval₂ τ (fun l => Ideal.Quotient.mk I (y₀ l)) p)
    obtain ⟨a₂, h₂⟩ := Ideal.Quotient.mk_surjective (MvPolynomial.eval₂ τ (fun l => Ideal.Quotient.mk I (y₀ l)) q)
    have := add (hp a₁ h₁) (hq a₂ h₂)
    simp only [eval₂_add]
    refine of_sub_mem this (Ideal.Quotient.eq.1 ?_)
    rw [map_add, h₁, h₂, ha, eval₂_add]
  | mul_X p n hp =>
    obtain ⟨a₁, h₁⟩ := Ideal.Quotient.mk_surjective (MvPolynomial.eval₂ τ (fun l => Ideal.Quotient.mk I (y₀ l)) p)
    have := mul (hp a₁ h₁) (hy n)
    simp only [eval₂_mul, eval₂_X]
    refine of_sub_mem this (Ideal.Quotient.eq.1 ?_)
    rw [map_mul, h₁, ha, eval₂_mul, eval₂_X]

variable [IsUltrametricDist F] [CompleteSpace F]

theorem norm_sub_lt_one_and_norm_le_one {f : (A →+* F) → F} {a : A} (hf : IsPresentedFunctionWithResidue g I f a) (π : A →+* F) (hπ : Desingularization.HenselianFunctions.IsAdmissible I π) :
    ‖f π - π a‖ < 1 ∧ ‖f π‖ ≤ 1 := by
  by_cases h : IsGround g
  · letI : Field g := h.1.toField
    exact Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions.RingOperations.norm_sub_lt_one_and_norm_le_one (fun P π hπ => (UniqueSolutionOnBall.existsUnique_isSolutionAt_of_isAdmissible P π hπ).exists) ((iff_overGroundField_of_isGround h).1 hf) π hπ
  · exact Desingularization.HenselianFunctions.IsHenselianFunction.norm_sub_lt_one_and_norm_le_one ((iff_isHenselianFunctionWithResidue_of_not_isGround h).1 hf) π hπ

theorem presentedFunctionRingOps : PresentedFunctionRingOps A F g I :=
  ⟨const, fun _ _ _ _ hf hg => ⟨add hf hg, mul hf hg, neg hf⟩, fun _ _ _ hf h => of_sub_mem hf h,
    fun _ _ _ hf h => congr hf h, fun _ _ hf π hπ => norm_sub_lt_one_and_norm_le_one hf π hπ, fun _ _ _ hf hu => inv hf hu⟩

theorem presentedFunctionImplicitRoots : PresentedFunctionImplicitRoots A F g I := by
  intro B _ T τ hT m G y₀ hG hU
  by_cases h : IsGround g
  · letI : Field g := h.1.toField
    obtain ⟨y, h1, h2⟩ := HenselianFunctions.ImplicitFunctions.closedUnderImplicitFunctions_of_existsUniqueSolution (κ := g) (I := I) (F := F)
      (fun P π hπ => UniqueSolutionOnBall.existsUnique_isSolutionAt_of_isAdmissible P π hπ) B T τ (fun b a hb => (iff_overGroundField_of_isGround h).1 (hT b a hb)) m G y₀ hG hU
    exact ⟨y, fun l => (iff_overGroundField_of_isGround h).2 (h1 l), h2⟩
  · obtain ⟨y, h1, h2⟩ := Desingularization.HenselianFunctions.IsHenselianFunction.henselianFunctionHensel_of_completeSpace (I := I) (F := F) B T τ (fun b a hb => (iff_isHenselianFunctionWithResidue_of_not_isGround h).1 (hT b a hb)) m G y₀ hG hU
    exact ⟨y, fun l => (iff_isHenselianFunctionWithResidue_of_not_isGround h).2 (h1 l), h2⟩

theorem comp_isometry {f : (A →+* F) → F} {a : A} (hf : IsPresentedFunctionWithResidue g I f a) (j : F →+* F) (hj : ∀ z, ‖j z‖ = ‖z‖)
    (π : A →+* F) (hπ : Desingularization.HenselianFunctions.IsAdmissible I π) : f (j.comp π) = j (f π) := by
  by_cases h : IsGround g
  · letI : Field g := h.1.toField
    exact Desingularization.LogResolution.ThickLocalUniformization.henselValues.apply_comp_isometry_eq j hj ((iff_overGroundField_of_isGround h).1 hf) π hπ
  obtain ⟨p, z, -, hfz⟩ := (iff_isHenselianFunctionWithResidue_of_not_isGround h).1 hf
  obtain ⟨y, hy, -⟩ := Desingularization.HenselianFunctions.IsHenselianFunction.existsUnique_isHenselSolution p π hπ
  have hπ' : Desingularization.HenselianFunctions.IsAdmissible I (j.comp π) :=
    ⟨fun a => by simpa [hj] using hπ.1 a, fun a ha => by simpa [hj] using hπ.2 a ha⟩
  have hy' : p.IsHenselSolution (j.comp π) (fun i => j (y i)) := by
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have := eval₂_comp_left j π y (p.G i)
      rw [hy.1 i, map_zero] at this
      exact this.symm
    · have := hy.2 i
      rw [RingHom.comp_apply, ← map_sub, hj]; exact this
  rw [hfz _ hπ' _ hy', hfz π hπ y hy]
  exact (eval₂_comp_left j π y z).symm

theorem apply_comp_isometry {f : (A →+* F) → F} {a : A} (hf : IsPresentedFunctionWithResidue g I f a) (π : A →+* F) (hπ : Desingularization.HenselianFunctions.IsAdmissible I π) (j : F →+* F)
    (hj : ∀ z, ‖j z‖ = ‖z‖) : f (j.comp π) = j (f π) := comp_isometry hf j hj π hπ

end IsPresentedFunction
end Desingularization.LogResolution.PushedBall
