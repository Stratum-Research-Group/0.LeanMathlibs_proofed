import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.EvaluationModUniformizer
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnramifiedAtUniformizer

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood

section
variable {A : Type u} [CommRing A] (π : A) {N : Type*} [AddCommGroup N] [Module A N]

noncomputable abbrev quotientModule (hN : ∀ n : N, π • n = 0) : Module (A ⧸ Ideal.span {π}) N :=
  Module.IsTorsionBySet.module (I := Ideal.span {π})
    ((Module.isTorsionBySet_span_singleton_iff π).mpr fun n => hN n)

variable {π}

theorem map_eq_of_mk_eq (hN : ∀ n : N, π • n = 0) (D : A →+ N) (hL : ∀ a b, D (a * b) = a • D b + b • D a)
    (hDπ : D π = 0) {a a' : A} (h : Ideal.Quotient.mk (Ideal.span {π}) a = Ideal.Quotient.mk _ a') :
    D a = D a' := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton'] at h
  obtain ⟨c, hc⟩ := h
  have h0 : D (a - a') = 0 := by rw [← hc, hL, hDπ, smul_zero, zero_add, hN]
  rwa [map_sub, sub_eq_zero] at h0

noncomputable def onQuotient (D : A →+ N) (f : A ⧸ Ideal.span {π}) : N :=
  D (Function.surjInv Ideal.Quotient.mk_surjective f)

variable (hN : ∀ n : N, π • n = 0) (D : A →+ N) (hL : ∀ a b, D (a * b) = a • D b + b • D a) (hDπ : D π = 0)
include hN hL hDπ

theorem quotientDerivation_mk (a : A) : onQuotient D (Ideal.Quotient.mk (Ideal.span {π}) a) = D a :=
  map_eq_of_mk_eq hN D hL hDπ (Function.surjInv_eq (f := Ideal.Quotient.mk (Ideal.span {π})) Ideal.Quotient.mk_surjective _)

theorem map_one_eq_zero : D 1 = 0 := by
  have h := hL 1 1
  rw [one_mul, one_smul] at h
  simpa using h

theorem quotientDerivation_add (f g : A ⧸ Ideal.span {π}) : onQuotient D (f + g) = onQuotient D f + onQuotient D g := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective f
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective g
  rw [← map_add, quotientDerivation_mk hN D hL hDπ, quotientDerivation_mk hN D hL hDπ, quotientDerivation_mk hN D hL hDπ, map_add]

theorem quotientDerivation_mul (f g : A ⧸ Ideal.span {π}) :
    letI := quotientModule π hN
    onQuotient D (f * g) = f • onQuotient D g + g • onQuotient D f := by
  letI := quotientModule π hN
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective f
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective g
  rw [← map_mul, quotientDerivation_mk hN D hL hDπ, quotientDerivation_mk hN D hL hDπ, quotientDerivation_mk hN D hL hDπ, hL]
  rfl

def kerSubring : Subring (A ⧸ Ideal.span {π}) where
  carrier := {f | onQuotient D f = 0}
  mul_mem' {f g} hf hg := by
    letI := quotientModule π hN
    simp only [Set.mem_ofPred_eq] at *
    rw [quotientDerivation_mul hN D hL hDπ, hf, hg, smul_zero, smul_zero, add_zero]
  one_mem' := by
    show onQuotient D 1 = 0
    rw [← map_one (Ideal.Quotient.mk (Ideal.span {π})), quotientDerivation_mk hN D hL hDπ, map_one_eq_zero hN D hL hDπ]
  add_mem' {f g} hf hg := by
    simp only [Set.mem_ofPred_eq] at *
    rw [quotientDerivation_add hN D hL hDπ, hf, hg, add_zero]
  zero_mem' := by
    show onQuotient D 0 = 0
    rw [← map_zero (Ideal.Quotient.mk (Ideal.span {π})), quotientDerivation_mk hN D hL hDπ, map_zero]
  neg_mem' {f} hf := by
    simp only [Set.mem_ofPred_eq] at *
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective f
    rw [quotientDerivation_mk hN D hL hDπ] at hf
    rw [← map_neg, quotientDerivation_mk hN D hL hDπ, map_neg, hf, neg_zero]

theorem mem_constants_iff {f : A ⧸ Ideal.span {π}} : f ∈ kerSubring hN D hL hDπ ↔ onQuotient D f = 0 := Iff.rfl

theorem mk_mem_constants_iff (a : A) : Ideal.Quotient.mk (Ideal.span {π}) a ∈ kerSubring hN D hL hDπ ↔ D a = 0 := by
  rw [mem_constants_iff, quotientDerivation_mk hN D hL hDπ]

theorem mem_constants_of_mul_unit_mem {f w : A ⧸ Ideal.span {π}} (hw : IsUnit w) (h1 : f * w ∈ kerSubring hN D hL hDπ)
    (h2 : w ∈ kerSubring hN D hL hDπ) : f ∈ kerSubring hN D hL hDπ := by
  letI := quotientModule π hN
  rw [mem_constants_iff] at *
  have h := quotientDerivation_mul hN D hL hDπ f w
  rw [h1, h2, smul_zero, zero_add] at h
  exact (hw.smul_left_cancel).mp (h.symm.trans (smul_zero w).symm)

end

section
variable {kb A : Type u} [Field kb] [CommRing A] [Algebra kb A] {π : A} {r M Eω nB : ℕ} {E : Type u} [CommRing E]
  [Algebra (IntegralCoordinateRing kb r M) E] {τ : ZeroSectionNbhdMap E nB} {X : Fin r → A} {θB : Fin M → A} {ω : Fin Eω → A}
  {sb : Localization.Away τ.h →+* A ⧸ Ideal.span {π}}

theorem map_eq_zero_of_formallyUnramified [Algebra.FormallyUnramified (IntegralCoordinateRing kb r M) E] {bix : Fin nB → Fin Eω}
    {s : E →+* A ⧸ Ideal.span {π}} {sb' : Localization.Away τ.h →+* A ⧸ Ideal.span {π}}
    (hsbω : ∀ c, sb (τ.fiberCoord c) = Ideal.Quotient.mk _ (ω (bix c)))
    (hsb' : sb'.comp τ.baseMap = sb.comp τ.tau) (hsb'b : ∀ c, sb' (τ.fiberCoord c) = -sb (τ.fiberCoord c))
    (hsb's : sb'.comp τ.tau = s)
    {e : kb →+* E} (hC : ∀ c : kb, s (e c) = algebraMap kb _ c)
    (hX : ∀ a, sb (τ.tau (algebraMap (IntegralCoordinateRing kb r M) E (MvPolynomial.X (Sum.inl a)))) = Ideal.Quotient.mk _ (X a))
    (hθ : ∀ m, sb (τ.tau (algebraMap (IntegralCoordinateRing kb r M) E (MvPolynomial.X (Sum.inr m)))) = Ideal.Quotient.mk _ (θB m))
    (hloc : ∀ f : A ⧸ Ideal.span {π}, ∃ u w, IsUnit w ∧ f * w = u ∧
      u ∈ Algebra.adjoin kb (Set.range s ∪ Set.range fun b => Ideal.Quotient.mk (Ideal.span {π}) (ω b)) ∧
      w ∈ Algebra.adjoin kb (Set.range s ∪ Set.range fun b => Ideal.Quotient.mk (Ideal.span {π}) (ω b)))
    {N : Type*} [AddCommGroup N] [Module A N] (hN : ∀ n : N, π • n = 0) (D : A →+ N)
    (hL : ∀ a b, D (a * b) = a • D b + b • D a)
    (hP : ∀ p, D (MvPolynomial.aeval (R := ℤ) (Sum.elim X (Sum.elim θB ω)) p) = 0)
    (hπ : ∃ p, MvPolynomial.aeval (R := ℤ) (Sum.elim X (Sum.elim θB ω)) p = π) (a : A) : D a = 0 := by
  have hDπ : D π = 0 := by obtain ⟨p, rfl⟩ := hπ; exact hP p
  letI := quotientModule π hN
  have hz : ∀ p, Ideal.Quotient.mk (Ideal.span {π}) (MvPolynomial.aeval (R := ℤ) (Sum.elim X (Sum.elim θB ω)) p) ∈
      kerSubring hN D hL hDπ := fun p => (mk_mem_constants_iff hN D hL hDπ _).mpr (hP p)
  let t : E →+* A ⧸ Ideal.span {π} := sb.comp τ.tau
  letI : Module E N := Module.compHom N t
  letI : Module (IntegralCoordinateRing kb r M) N := Module.compHom N (t.comp (algebraMap (IntegralCoordinateRing kb r M) E))
  haveI : IsScalarTower (IntegralCoordinateRing kb r M) E N := ⟨fun p e n => by
    show t (p • e) • n = t (algebraMap _ E p) • (t e • n)
    rw [Algebra.smul_def, map_mul, mul_smul]⟩
  have htP : ∀ p, onQuotient D (t (algebraMap (IntegralCoordinateRing kb r M) E p)) = 0 := fun p => by
    rw [← mem_constants_iff hN D hL hDπ]
    induction p using MvPolynomial.induction_on with
    | C c =>
      obtain ⟨n⟩ := c
      have : (MvPolynomial.C (ULift.up n) : IntegralCoordinateRing kb r M) = (n : IntegralCoordinateRing kb r M) := by
        rw [← map_intCast (MvPolynomial.C : ULift.{u} ℤ →+* IntegralCoordinateRing kb r M)]; rfl
      rw [this, map_intCast, map_intCast]; exact intCast_mem _ n
    | add p q hp hq => rw [map_add, map_add]; exact (kerSubring hN D hL hDπ).add_mem hp hq
    | mul_X p c hp =>
      rw [map_mul, map_mul]
      refine (kerSubring hN D hL hDπ).mul_mem hp ?_
      rcases c with c | c
      · rw [show t _ = _ from hX c]; simpa using hz (MvPolynomial.X (Sum.inl c))
      · rw [show t _ = _ from hθ c]; simpa using hz (MvPolynomial.X (Sum.inr (Sum.inl c)))
  let δl : E →ₗ[IntegralCoordinateRing kb r M] N :=
    { toFun := fun e => onQuotient D (t e)
      map_add' := fun e₁ e₂ => by simp only [map_add]; exact quotientDerivation_add hN D hL hDπ _ _
      map_smul' := fun p e => by
        show onQuotient D (t (p • e)) = t (algebraMap _ E p) • onQuotient D (t e)
        rw [Algebra.smul_def, map_mul, quotientDerivation_mul hN D hL hDπ, htP, smul_zero, add_zero] }
  let δ : Derivation (IntegralCoordinateRing kb r M) E N := Derivation.mk' δl fun e₁ e₂ => by
    show onQuotient D (t (e₁ * e₂)) = t e₁ • onQuotient D (t e₂) + t e₂ • onQuotient D (t e₁)
    rw [map_mul, quotientDerivation_mul hN D hL hDπ]
  have ht : ∀ e, t e ∈ kerSubring hN D hL hDπ := fun e => by
    have h0 : δ e = 0 := by
      rw [← Derivation.liftKaehlerDifferential_comp_D δ e,
        Subsingleton.elim (KaehlerDifferential.D (IntegralCoordinateRing kb r M) E e) 0, map_zero]
    exact (mem_constants_iff hN D hL hDπ).mpr h0
  have hpoly : ∀ p : MvPolynomial (Fin nB) E, sb' (algebraMap _ (Localization.Away τ.h) p) ∈ kerSubring hN D hL hDπ := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C e =>
      have h1 : sb' (algebraMap _ (Localization.Away τ.h) (MvPolynomial.C e : MvPolynomial (Fin nB) E)) = t e :=
        RingHom.congr_fun hsb' e
      rw [h1]; exact ht e
    | add p q hp hq => rw [map_add, map_add]; exact (kerSubring hN D hL hDπ).add_mem hp hq
    | mul_X p c hp =>
      rw [map_mul, map_mul]
      refine (kerSubring hN D hL hDπ).mul_mem hp ?_
      have h1 : sb' (algebraMap _ (Localization.Away τ.h) (MvPolynomial.X c)) = sb' (τ.fiberCoord c) := rfl
      rw [h1, hsb'b, hsbω]
      refine (kerSubring hN D hL hDπ).neg_mem ?_
      simpa using hz (MvPolynomial.X (Sum.inr (Sum.inr (bix c))))
  have hsb'V : ∀ x, sb' x ∈ kerSubring hN D hL hDπ := by
    intro x
    obtain ⟨⟨p, ⟨m, hm⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers τ.h) x
    have hu : IsUnit (sb' (algebraMap _ (Localization.Away τ.h) m)) :=
      (IsLocalization.map_units (Localization.Away τ.h) (⟨m, hm⟩ : Submonoid.powers τ.h)).map sb'
    refine mem_constants_of_mul_unit_mem hN D hL hDπ hu ?_ (hpoly m)
    rw [← map_mul, IsLocalization.mk'_spec]; exact hpoly p
  have hs : ∀ e, s e ∈ kerSubring hN D hL hDπ := fun e => by
    rw [← hsb's]; exact hsb'V _
  have hadj : ∀ f ∈ Algebra.adjoin kb (Set.range s ∪ Set.range fun b => Ideal.Quotient.mk (Ideal.span {π}) (ω b)),
      f ∈ kerSubring hN D hL hDπ := by
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨e, rfl⟩ | ⟨b, rfl⟩
      · exact hs e
      · simpa using hz (MvPolynomial.X (Sum.inr (Sum.inr b)))
    | algebraMap c => rw [← hC]; exact hs _
    | add x y _ _ hx hy => exact (kerSubring hN D hL hDπ).add_mem hx hy
    | mul x y _ _ hx hy => exact (kerSubring hN D hL hDπ).mul_mem hx hy
  obtain ⟨u, w, hw, hfw, hu, hw'⟩ := hloc (Ideal.Quotient.mk _ a)
  rw [← mk_mem_constants_iff hN D hL hDπ]
  exact mem_constants_of_mul_unit_mem hN D hL hDπ hw (hfw ▸ hadj u hu) (hadj w hw')

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.UnramifiedAtUniformizer
