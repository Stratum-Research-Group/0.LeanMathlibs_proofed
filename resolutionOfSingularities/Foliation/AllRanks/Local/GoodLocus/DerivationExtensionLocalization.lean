import Mathlib
import Foliation.AllRanks.Local.GoodLocus.StronglyGoodLocusStatements
import Foliation.AllRanks.Local.GoodLocus.IsotropyActionOnConormal

namespace Foliation.AllRanks.Local.GoodLocus

open IsLocalRing Statement.RationalCharts Foliation.Statement

section Der
variable {R S T M : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
  [Algebra S T] [IsScalarTower R S T] [AddCommGroup M] [Module T M] [Module S M] [Module R M]
  [IsScalarTower S T M] [IsScalarTower R T M] [IsScalarTower R S M]

theorem exists_derivation_extend_of_formallyEtale [Algebra.FormallyEtale S T] (D : Derivation R S M) :
    ∃ D' : Derivation R T M, ∀ s, D' (algebraMap S T s) = D s := by
  let L₀ : KaehlerDifferential R S →ₗ[S] M := D.liftKaehlerDifferential
  let L₁ : TensorProduct S T (KaehlerDifferential R S) →ₗ[T] M := L₀.liftBaseChange T
  let L₂ : KaehlerDifferential R T →ₗ[T] M := L₁ ∘ₗ
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R S T).symm.toLinearMap
  refine ⟨L₂.compDer (KaehlerDifferential.D R T), fun s => ?_⟩
  simp [L₂, L₁, L₀, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

theorem derivation_ext_of_formallyUnramified [Algebra.FormallyUnramified S T] (D₁ D₂ : Derivation R T M)
    (h : ∀ s, D₁ (algebraMap S T s) = D₂ (algebraMap S T s)) : D₁ = D₂ := by
  let E := D₁ - D₂
  have hE : ∀ s, E (algebraMap S T s) = 0 := fun s => by simp [E, h]
  let E' : Derivation S T M :=
    { toFun := E
      map_add' := E.map_add
      map_smul' := fun s t => by
        simp only [RingHom.id_apply]
        rw [Algebra.smul_def, E.leibniz, hE, smul_zero, add_zero, algebraMap_smul]
      map_one_eq_zero' := E.map_one_eq_zero
      leibniz' := E.leibniz }
  have h0 : E'.liftKaehlerDifferential = 0 :=
    LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]
  ext t
  have h1 := E'.liftKaehlerDifferential_comp_D t
  rw [h0] at h1
  have h2 : E t = 0 := (by simpa using h1.symm : E' t = 0)
  exact sub_eq_zero.mp h2

end Der

section Ext

variable {k B T : Type*} [Field k] [CommRing B] [Algebra k B] [CommRing T] [Algebra k T] [Algebra B T]
  [IsScalarTower k B T]

def IsExtensionOf (θ' : Derivation k T T) (θ : Derivation k B B) : Prop :=
  ∀ b, θ' (algebraMap B T b) = algebraMap B T (θ b)

theorem exists_isExtensionOf [Algebra.FormallyEtale B T] (θ : Derivation k B B) : ∃ θ' : Derivation k T T, IsExtensionOf θ' θ := by
  obtain ⟨D', hD'⟩ := exists_derivation_extend_of_formallyEtale (R := k) (S := B) (T := T) (M := T) ((Algebra.linearMap B T).compDer θ)
  exact ⟨D', fun b => by rw [hD']; rfl⟩

theorem isExtensionOf_unique [Algebra.FormallyUnramified B T] {θ₁ θ₂ : Derivation k T T} {θ : Derivation k B B}
    (h₁ : IsExtensionOf θ₁ θ) (h₂ : IsExtensionOf θ₂ θ) : θ₁ = θ₂ :=
  derivation_ext_of_formallyUnramified (S := B) θ₁ θ₂ fun b => by rw [h₁, h₂]

theorem IsExtensionOf.add {θ₁' θ₂' : Derivation k T T} {θ₁ θ₂ : Derivation k B B} (h₁ : IsExtensionOf θ₁' θ₁)
    (h₂ : IsExtensionOf θ₂' θ₂) : IsExtensionOf (θ₁' + θ₂') (θ₁ + θ₂) := fun b => by
  simp [h₁ b, h₂ b]

theorem IsExtensionOf.smul {θ' : Derivation k T T} {θ : Derivation k B B} (h : IsExtensionOf θ' θ) (c : B) :
    IsExtensionOf (algebraMap B T c • θ') (c • θ) := fun b => by
  simp [h b, Algebra.smul_def]

theorem IsExtensionOf.zero : IsExtensionOf (0 : Derivation k T T) (0 : Derivation k B B) := fun b => by simp

theorem IsExtensionOf.sum {ι : Type*} (s : Finset ι) {θ' : ι → Derivation k T T} {θ : ι → Derivation k B B}
    (h : ∀ i, IsExtensionOf (θ' i) (θ i)) : IsExtensionOf (∑ i ∈ s, θ' i) (∑ i ∈ s, θ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact (h a).add ih

theorem IsExtensionOf.lie {θ₁' θ₂' : Derivation k T T} {θ₁ θ₂ : Derivation k B B} (h₁ : IsExtensionOf θ₁' θ₁)
    (h₂ : IsExtensionOf θ₂' θ₂) : IsExtensionOf ⁅θ₁', θ₂'⁆ ⁅θ₁, θ₂⁆ := fun b => by
  simp only [Derivation.commutator_apply, h₁ b, h₂ b, h₁ _, h₂ _, map_sub]

end Ext

section Loc

variable {k B : Type*} [Field k] [CommRing B] [Algebra k B] (p : Ideal B) [p.IsPrime]

theorem exists_primeCompl_smul_isExtensionOf_of_mem_localizeDerivationModule (TT : Submodule B (Derivation k B B)) {x : Derivation k (Localization.AtPrime p)
    (Localization.AtPrime p)} (hx : x ∈ localizeDerivationModule TT p) :
    ∃ s : p.primeCompl, ∃ Z ∈ TT, IsExtensionOf (algebraMap B (Localization.AtPrime p) s • x) Z := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨θ, hθ, hx⟩ := hx
    exact ⟨1, θ, hθ, fun b => by simpa using hx b⟩
  | zero => exact ⟨1, 0, TT.zero_mem, by simpa using IsExtensionOf.zero⟩
  | add x y _ _ hx hy =>
    obtain ⟨s₁, Z₁, hZ₁, h₁⟩ := hx
    obtain ⟨s₂, Z₂, hZ₂, h₂⟩ := hy
    refine ⟨s₁ * s₂, (s₂ : B) • Z₁ + (s₁ : B) • Z₂, add_mem (TT.smul_mem _ hZ₁) (TT.smul_mem _ hZ₂), ?_⟩
    have e : algebraMap B (Localization.AtPrime p) ((s₁ * s₂ : p.primeCompl) : B) • (x + y) =
        algebraMap B (Localization.AtPrime p) (s₂ : B) • (algebraMap B (Localization.AtPrime p) (s₁ : B) • x) +
        algebraMap B (Localization.AtPrime p) (s₁ : B) • (algebraMap B (Localization.AtPrime p) (s₂ : B) • y) := by
      simp only [Submonoid.coe_mul, map_mul, smul_add, smul_smul, mul_comm]
    rw [e]
    exact (h₁.smul _).add (h₂.smul _)
  | smul c x _ hx =>
    obtain ⟨s₁, Z₁, hZ₁, h₁⟩ := hx
    obtain ⟨⟨a, t⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl c
    refine ⟨t * s₁, a • Z₁, TT.smul_mem _ hZ₁, ?_⟩
    have e : algebraMap B (Localization.AtPrime p) ((t * s₁ : p.primeCompl) : B) •
        (IsLocalization.mk' (Localization.AtPrime p) a t • x) =
        algebraMap B (Localization.AtPrime p) a • (algebraMap B (Localization.AtPrime p) (s₁ : B) • x) := by
      rw [smul_smul, smul_smul, Submonoid.coe_mul, map_mul, mul_comm (algebraMap B _ (t : B)), mul_assoc,
        mul_comm (algebraMap B _ (t : B)), IsLocalization.mk'_spec, mul_comm]
    simp only [] at e ⊢
    rw [e]
    exact h₁.smul a

variable {p}

theorem mem_localizeDerivationModule_of_isExtensionOf (TT : Submodule B (Derivation k B B)) {θ : Derivation k B B} (hθ : θ ∈ TT)
    {θ' : Derivation k (Localization.AtPrime p) (Localization.AtPrime p)} (h : IsExtensionOf θ' θ) : θ' ∈ localizeDerivationModule TT p :=
  Submodule.subset_span ⟨θ, hθ, h⟩

theorem localizeDerivationModule_fg (TT : Submodule B (Derivation k B B)) (hfin : Module.Finite B TT) : (localizeDerivationModule TT p).FG := by
  obtain ⟨S, hSfin, hS⟩ := Submodule.fg_def.1 (Module.Finite.iff_fg.1 hfin)
  choose E hE using fun θ : Derivation k B B => exists_isExtensionOf (k := k) (T := Localization.AtPrime p) θ
  have hspan : ∀ θ ∈ Submodule.span B S, E θ ∈ Submodule.span (Localization.AtPrime p) (E '' S) := by
    intro θ hθ
    induction hθ using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => rw [isExtensionOf_unique (hE 0) IsExtensionOf.zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      rw [isExtensionOf_unique (hE (x + y)) ((hE x).add (hE y))]; exact add_mem hx hy
    | smul c x _ hx =>
      rw [isExtensionOf_unique (hE (c • x)) ((hE x).smul c)]; exact Submodule.smul_mem _ _ hx
  have heq : localizeDerivationModule TT p = Submodule.span (Localization.AtPrime p) (E '' S) := by
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro θ' ⟨θ, hθ, h⟩
      rw [isExtensionOf_unique h (hE θ)]
      exact hspan θ (hS ▸ hθ)
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨θ, hθ, rfl⟩
      exact mem_localizeDerivationModule_of_isExtensionOf TT (hS ▸ Submodule.subset_span hθ) (hE θ)
  rw [heq]
  exact Submodule.fg_def.2 ⟨_, hSfin.image E, rfl⟩

theorem isInvolutive_localizeDerivationModule (TT : Submodule B (Derivation k B B)) (hinv : IsInvolutive TT) :
    IsInvolutive (localizeDerivationModule TT p) := by
  set G : Set (Derivation k (Localization.AtPrime p) (Localization.AtPrime p)) :=
    {θ' | ∃ θ ∈ TT, ∀ b : B, θ' (algebraMap B (Localization.AtPrime p) b) =
      algebraMap B (Localization.AtPrime p) (θ b)} with hG
  have hGG : ∀ X ∈ G, ∀ Y ∈ G, ⁅X, Y⁆ ∈ G := by
    rintro X ⟨θ, hθ, hX⟩ Y ⟨η, hη, hY⟩
    exact ⟨⁅θ, η⁆, hinv θ hθ η hη, IsExtensionOf.lie (B := B) hX hY⟩
  have h1 : ∀ X ∈ Submodule.span (Localization.AtPrime p) G, ∀ Y ∈ G,
      ⁅X, Y⁆ ∈ Submodule.span (Localization.AtPrime p) G := by
    intro X hX Y hY
    induction hX using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (hGG x hx Y hY)
    | zero => simp
    | add x y _ _ hx hy => rw [add_lie]; exact add_mem hx hy
    | smul c x hxm hx =>
      rw [derivation_lie_smul_left]
      exact sub_mem (Submodule.smul_mem _ _ hx) (Submodule.smul_mem _ _ hxm)
  intro X hX Y hY
  change ⁅X, Y⁆ ∈ Submodule.span (Localization.AtPrime p) G
  induction hY using Submodule.span_induction with
  | mem y hy => exact h1 X hX y hy
  | zero => simp
  | add x y _ _ hx hy => rw [lie_add]; exact add_mem hx hy
  | smul c y hym hy =>
    rw [derivation_lie_smul_right]
    exact add_mem (Submodule.smul_mem _ _ hy) (Submodule.smul_mem _ _ hym)

theorem residue_algebraMap_surjective_of_isMaximal [IsAlgClosed k] [Algebra.FiniteType k B] (hp : p.IsMaximal) :
    Function.Surjective ((residue (Localization.AtPrime p)).comp (algebraMap k (Localization.AtPrime p))) := by
  let _ : Field (B ⧸ p) := Ideal.Quotient.field p
  have : Module.Finite k (B ⧸ p) := finite_of_finite_type_of_isJacobsonRing k (B ⧸ p)
  have hbij : Function.Bijective (algebraMap k (B ⧸ p)) := by
    apply IsAlgClosed.ringHom_bijective_of_isIntegral
    exact fun x => Algebra.IsIntegral.isIntegral x
  have hB : ∀ b : B, ∃ c : k, b - algebraMap k B c ∈ p := fun b => by
    obtain ⟨c, hc⟩ := hbij.2 (Ideal.Quotient.mk p b)
    refine ⟨c, ?_⟩
    rw [← Ideal.Quotient.eq, ← hc]
    rfl
  have hres : ∀ b : B, ∀ c : k, b - algebraMap k B c ∈ p →
      residue (Localization.AtPrime p) (algebraMap B (Localization.AtPrime p) b) =
        residue (Localization.AtPrime p) (algebraMap k (Localization.AtPrime p) c) := by
    intro b c h
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, IsScalarTower.algebraMap_apply k B (Localization.AtPrime p),
      ← map_sub]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime p) p _).2 h
  intro y
  obtain ⟨x, rfl⟩ := residue_surjective (R := Localization.AtPrime p) y
  obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl x
  obtain ⟨cb, hcb⟩ := hB b
  obtain ⟨cs, hcs⟩ := hB s
  have hcs0 : cs ≠ 0 := by
    rintro rfl
    apply s.2
    simpa using hcs
  refine ⟨cb / cs, ?_⟩
  have hspec := congrArg (residue (Localization.AtPrime p))
    (IsLocalization.mk'_spec (Localization.AtPrime p) b s)
  rw [map_mul, hres b cb hcb, hres s cs hcs] at hspec
  have hne : residue (Localization.AtPrime p) (algebraMap k (Localization.AtPrime p) cs) ≠ 0 := by
    rw [← RingHom.comp_apply]
    exact (map_ne_zero _).2 hcs0
  simp only [RingHom.comp_apply, map_div₀]
  rw [div_eq_iff hne, ← hspec]

end Loc

end Foliation.AllRanks.Local.GoodLocus
