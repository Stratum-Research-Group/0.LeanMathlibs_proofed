import Mathlib
import Foliation.EquivariantResolution.MaxContactLemmaStatements
import Foliation.EquivariantResolution.DerivationSheafStatement
import Foliation.EquivariantResolution.DerivationLiftToBlowup
import Foliation.EquivariantResolution.BlowupLift
import Foliation.EquivariantResolution.DerivationSheaf

universe u

open AlgebraicGeometry CategoryTheory Opposite

namespace Foliation.EquivariantResolution

open Statement

section

theorem derivIdealIter_pow_add_mul_le (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (Z K : Ideal S) : ∀ (j n : ℕ),
    Hironaka.derivIdealIter k j (Z ^ (n + j) * K) ≤ Z ^ n * Hironaka.derivIdealIter k j K
  | 0, n => by simp [Hironaka.derivIdealIter_zero]
  | j + 1, n => by
    rw [Hironaka.derivIdealIter_succ, Hironaka.derivIdealIter_succ]
    have ih := derivIdealIter_pow_add_mul_le k Z K j (n + 1)
    rw [show n + 1 + j = n + (j + 1) by omega] at ih
    refine (Hironaka.derivIdeal_mono k ih).trans ?_
    refine (Hironaka.derivIdeal_mul_le k _ _).trans (sup_le ?_ ?_)
    · exact Ideal.mul_mono (Ideal.pow_le_pow_right (by omega)) le_rfl
    · rw [mul_comm]
      exact Ideal.mul_mono (Hironaka.derivIdeal_pow_succ_le_pow k Z n)
        (Hironaka.le_derivIdeal k _)

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}

theorem der_mem_ideal_affineBasicOpen (η : SchemeDerivation k X p) (J : X.IdealSheafData) (V : X.affineOpens)
    (hV : ∀ t ∈ J.ideal V, η.der V t ∈ J.ideal V) (f : Γ(X, V.1)) :
    ∀ y ∈ J.ideal (X.affineBasicOpen f), η.der (X.affineBasicOpen f) y ∈ J.ideal (X.affineBasicOpen f) := by
  intro y hy
  let W := X.affineBasicOpen f
  have hWV : W.1 ≤ V.1 := X.basicOpen_le f
  haveI := V.2.isLocalization_basicOpen f
  have hy' : y ∈ (J.ideal V).map (algebraMap Γ(X, V.1) Γ(X, X.basicOpen f)) := by
    rw [← J.map_ideal_basicOpen V f] at hy; exact hy
  obtain ⟨⟨⟨t, ht⟩, ⟨_, n, rfl⟩⟩, hyt⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (M := Submonoid.powers f)
      (S := Γ(X, X.basicOpen f))).mp hy'
  let ρ : Γ(X, V.1) →+* Γ(X, W.1) := (X.presheaf.map (homOfLE hWV).op).hom
  have hyt' : y * ρ (f ^ n) = ρ t := hyt
  letI := Hironaka.sectionsAlgebra k p W.1
  obtain ⟨D, hD⟩ := η.isDerivation W
  have h1 : η.der W (y * ρ (f ^ n)) ∈ J.ideal W := by
    rw [hyt', η.map_restrict V W hWV]
    exact J.ideal_le_comap_ideal (U := W) (V := V) hWV (hV t ht)
  rw [← hD, Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
  have h2 : ρ (f ^ n) * D y ∈ J.ideal W := by
    have h3 : y * D (ρ (f ^ n)) ∈ J.ideal W := Ideal.mul_mem_right _ _ hy
    have := Ideal.sub_mem _ h1 h3
    simpa using this
  have hu : IsUnit (ρ (f ^ n)) :=
    IsLocalization.map_units (M := Submonoid.powers f) (S := Γ(X, X.basicOpen f))
      (⟨f ^ n, n, rfl⟩ : Submonoid.powers f)
  rw [← hD]
  obtain ⟨v, hv⟩ := hu.exists_left_inv
  have := Ideal.mul_mem_left (J.ideal W) v h2
  rwa [← mul_assoc, hv, one_mul] at this

theorem preserves_of_affine_local (η : SchemeDerivation k X p) (J : X.IdealSheafData)
    (H : ∀ x : X, ∃ V : X.affineOpens, x ∈ V.1 ∧ ∀ t ∈ J.ideal V, η.der V t ∈ J.ideal V) :
    η.Preserves J := by
  intro U a ha
  apply mem_ideal_of_forall_mem_affineNbhd J U
  intro x hxU
  obtain ⟨V, hxV, hV⟩ := H x
  obtain ⟨f, g, hfg, hxf⟩ := exists_basicOpen_le_affine_inter V.2 U.2 x ⟨hxV, hxU⟩
  let W : X.affineOpens := X.affineBasicOpen (U := V) f
  have hWU : W.1 ≤ U.1 := by
    show X.basicOpen f ≤ U.1
    rw [hfg]; exact X.basicOpen_le g
  refine ⟨W, hWU, hxf, ?_⟩
  rw [← η.map_restrict U W hWU]
  exact der_mem_ideal_affineBasicOpen η J V hV f _ (J.ideal_le_comap_ideal (U := W) (V := U) hWU ha)

end

section

variable {k : Type u} [Field k] {X : Scheme.{u}}

def IsIdealLinearCombDerivations (p : X ⟶ Spec (CommRingCat.of k)) (N : X.IdealSheafData) (U : X.affineOpens)
    (F : Γ(X, U.1) → Γ(X, U.1)) : Prop :=
  ∃ (n : ℕ) (a : Fin n → Γ(X, U.1)) (d : Fin n → Γ(X, U.1) → Γ(X, U.1)),
    (∀ l, a l ∈ N.ideal U) ∧
    (∀ l, letI := Hironaka.sectionsAlgebra k p U.1
      ∃ D : Derivation k Γ(X, U.1) Γ(X, U.1), ⇑D = d l) ∧
    ∀ s, F s = ∑ l, a l * d l s

variable (p : X ⟶ Spec (CommRingCat.of k)) (N : X.IdealSheafData) (U : X.affineOpens)

theorem isIdealLinearCombDerivations_zero : IsIdealLinearCombDerivations p N U 0 :=
  ⟨0, Fin.elim0, Fin.elim0, fun l => l.elim0, fun l => l.elim0, fun s => by simp⟩

theorem isIdealLinearCombDerivations_add {F G : Γ(X, U.1) → Γ(X, U.1)} (hF : IsIdealLinearCombDerivations p N U F) (hG : IsIdealLinearCombDerivations p N U G) :
    IsIdealLinearCombDerivations p N U (F + G) := by
  obtain ⟨n₁, a₁, d₁, ha₁, hd₁, h₁⟩ := hF
  obtain ⟨n₂, a₂, d₂, ha₂, hd₂, h₂⟩ := hG
  refine ⟨n₁ + n₂, Fin.append a₁ a₂, Fin.append d₁ d₂, ?_, ?_, ?_⟩
  · intro l
    refine Fin.addCases (fun i => ?_) (fun i => ?_) l
    · rw [Fin.append_left]; exact ha₁ i
    · rw [Fin.append_right]; exact ha₂ i
  · intro l
    refine Fin.addCases (fun i => ?_) (fun i => ?_) l
    · rw [Fin.append_left]; exact hd₁ i
    · rw [Fin.append_right]; exact hd₂ i
  · intro s
    rw [Fin.sum_univ_add, Pi.add_apply, h₁, h₂]
    simp [Fin.append_left, Fin.append_right]

theorem isIdealLinearCombDerivations_mono {N' : X.IdealSheafData} (hN : N.ideal U ≤ N'.ideal U) {F : Γ(X, U.1) → Γ(X, U.1)}
    (hF : IsIdealLinearCombDerivations p N U F) : IsIdealLinearCombDerivations p N' U F := by
  obtain ⟨n, a, d, ha, hd, h⟩ := hF
  exact ⟨n, a, d, fun l => hN (ha l), hd, h⟩

theorem isIdealLinearCombDerivations_mul (Z : Ideal Γ(X, U.1)) {a : Γ(X, U.1)} (ha : a ∈ Z * N.ideal U)
    (d : Γ(X, U.1) → Γ(X, U.1))
    (hd : letI := Hironaka.sectionsAlgebra k p U.1
      ∃ D : Derivation k Γ(X, U.1) Γ(X, U.1), ⇑D = d) :
    IsIdealLinearCombDerivations p N U (fun s => a * d s) := by
  refine Submodule.mul_induction_on (C := fun a => IsIdealLinearCombDerivations p N U (fun s => a * d s)) ha ?_ ?_
  · intro z _ m hm
    letI := Hironaka.sectionsAlgebra k p U.1
    obtain ⟨D, hD⟩ := hd
    refine ⟨1, fun _ => m, fun _ => ⇑(z • D), fun _ => hm, fun _ => ⟨z • D, rfl⟩, fun s => ?_⟩
    simp [← hD]; ring
  · intro x y hx hy
    have := isIdealLinearCombDerivations_add p N U hx hy
    convert this using 1
    funext s; simp [add_mul]

end

open EquivariantResolution in

theorem maxContactPassesToDivisorQuotient : MaxContactPassesToDivisorQuotient.{u} := by
  intro k _ X p _ Z W' μ hμ η hη
  have hring : ∀ U : X.affineOpens,
      (Hironaka.derivIdealSheafIter k p (μ - 1) (Z ^ μ * W')).ideal U ≤
        Z.ideal U * (Hironaka.derivIdealSheafIter k p (μ - 1) W').ideal U := by
    intro U
    rw [Hironaka.derivIdealSheafIter_ideal, Hironaka.derivIdealSheafIter_ideal]
    have hZW : (Z ^ μ * W').ideal U = Z.ideal U ^ μ * W'.ideal U := rfl
    rw [hZW]
    letI := Hironaka.sectionsAlgebra k p U.1
    have := derivIdealIter_pow_add_mul_le k (Z.ideal U) (W'.ideal U) (μ - 1) 1
    rw [show 1 + (μ - 1) = μ by omega, pow_one] at this
    exact this
  constructor
  · apply preserves_of_affine_local
    intro x
    obtain ⟨U, hxU, n, a, d, ha, hd, hsum⟩ := hη x
    refine ⟨U, hxU, fun t ht => ?_⟩
    rw [hsum]
    refine Ideal.sum_mem _ (fun l _ => ?_)
    have h1 := hring U (ha l)
    have : a l ∈ Z.ideal U :=
      (Ideal.mul_le.mpr (fun z hz m _ => Ideal.mul_mem_right m _ hz) :
        Z.ideal U * (Hironaka.derivIdealSheafIter k p (μ - 1) W').ideal U ≤ Z.ideal U) h1
    exact Ideal.mul_mem_right _ _ this
  · intro x
    obtain ⟨U, hxU, n, a, d, ha, hd, hsum⟩ := hη x
    refine ⟨U, hxU, ?_⟩
    have heq : η.der U = ∑ l, (fun s => a l * d l s) := by
      funext s; rw [hsum, Finset.sum_apply]
    have : IsIdealLinearCombDerivations p (Hironaka.derivIdealSheafIter k p (μ - 1) W') U (η.der U) := by
      rw [heq]
      apply Finset.sum_induction _ (IsIdealLinearCombDerivations p (Hironaka.derivIdealSheafIter k p (μ - 1) W') U)
        (fun F G hF hG => isIdealLinearCombDerivations_add p _ U hF hG) (isIdealLinearCombDerivations_zero p _ U)
      intro l _
      exact isIdealLinearCombDerivations_mul p _ U (Z.ideal U) (hring U (ha l)) (d l) (hd l)
    exact this

open EquivariantResolution in

theorem maxContactPassesToControlledTransform_of_existsUniqueDerGlueOfAffineBasis (hG : ExistsUniqueDerGlueOfAffineBasis.{u}) : MaxContactPassesToControlledTransform.{u} := by
  intro k _ _ X X₁ p _ π _ Z E hZ hπ W μ hW hμ
  haveI hsm : AlgebraicGeometry.Smooth (π ≫ p) := Hironaka.smooth_comp_of_isBlowup hZ hπ
  intro η hη
  have hNZ : ∀ U : X.affineOpens,
      (Hironaka.derivIdealSheafIter k p (μ - 1) W).ideal U ≤ Z.ideal U := by
    intro U
    rw [Hironaka.derivIdealSheafIter_ideal]
    letI := Hironaka.sectionsAlgebra k p U.1
    have h1 : W.ideal U ≤ Z.ideal U ^ μ := hW U
    refine (Hironaka.derivIdealIter_mono k (μ - 1) h1).trans ?_
    refine (Hironaka.derivIdealIter_pow_le k (μ - 1) μ (Z.ideal U)).trans ?_
    rw [show μ - (μ - 1) = 1 by omega, pow_one]
  have hpres : η.Preserves Z := by
    apply preserves_of_affine_local
    intro x
    obtain ⟨U, hxU, n, a, d, ha, hd, hsum⟩ := hη x
    refine ⟨U, hxU, fun t ht => ?_⟩
    rw [hsum]
    exact Ideal.sum_mem _ (fun l _ => Ideal.mul_mem_right _ _ (hNZ U (ha l)))
  refine ⟨hpres, (existsUniqueLiftAlongBlowup_of_existsUniqueDerGlueOfAffineBasis hG k X X₁ p π Z hπ η hpres).exists, ?_⟩
  intro η' hη' x'
  obtain ⟨U, hxU, n, a, d, ha, hd, hsum⟩ := hη (π x')
  obtain ⟨W0, e0, hxW0, he0, hW0e⟩ := hπ.1 x'
  obtain ⟨f, hf, hxf⟩ := W0.2.exists_basicOpen_le (V := π ⁻¹ᵁ U.1) ⟨x', hxU⟩ hxW0
  let V' : X₁.affineOpens := X₁.affineBasicOpen (U := W0) f
  have hV'U : V'.1 ≤ π ⁻¹ᵁ U.1 := hf
  let e : Γ(X₁, V'.1) := (X₁.presheaf.map (homOfLE (X₁.basicOpen_le f)).op).hom e0
  have hV'e : (Z.comap π).ideal V' = Ideal.span {e} := by
    rw [← (Z.comap π).map_ideal_basicOpen W0 f, hW0e, Ideal.map_span, Set.image_singleton]; rfl
  have hGir := Hironaka.comap_derivIdealSheafIter_le_exceptionalIdeal_pow_mul k p π Z E hZ hπ W μ hW
    (μ - 1) (by omega)
  rw [show μ - (μ - 1) = 1 by omega, pow_one] at hGir
  let ψ := (π.appLE U.1 V'.1 hV'U).hom
  have hc : ∀ l, ∃ c ∈ (Hironaka.derivIdealSheafIter k (π ≫ p) (μ - 1)
      (Hironaka.controlledTransform π Z W μ hπ hW)).ideal V', e * c = ψ (a l) := by
    intro l
    have h1 : ψ (a l) ∈ ((Hironaka.derivIdealSheafIter k p (μ - 1) W).comap π).ideal V' := by
      rw [Scheme.IdealSheafData.comap_ideal_eq_map_appLE _ π U V' hV'U]
      exact Ideal.mem_map_of_mem _ (ha l)
    have h2 := hGir V' h1
    have h3 : (Desingularization.Blowup.exceptionalIdeal π Z * Hironaka.derivIdealSheafIter k (π ≫ p) (μ - 1)
        (Hironaka.controlledTransform π Z W μ hπ hW)).ideal V' =
        (Z.comap π).ideal V' * (Hironaka.derivIdealSheafIter k (π ≫ p) (μ - 1)
          (Hironaka.controlledTransform π Z W μ hπ hW)).ideal V' := rfl
    rw [h3, hV'e] at h2
    exact Ideal.mem_span_singleton_mul.mp h2
  choose c hcN hce using hc
  have hDl : ∀ l, ∃ Dl : Γ(X₁, V'.1) → Γ(X₁, V'.1),
      (letI := Hironaka.sectionsAlgebra k (π ≫ p) V'.1
        ∃ D' : Derivation k Γ(X₁, V'.1) Γ(X₁, V'.1), ⇑D' = Dl) ∧
      ∀ a, Dl (ψ a) = e * ψ (d l a) := by
    intro l
    letI := Hironaka.sectionsAlgebra k p U.1
    obtain ⟨D', hD'⟩ := hd l
    refine (existsUniqueRelativeLiftAlongBlowup k X X₁ p π Z hπ U V' hV'U (fun a => e * ψ (d l a)) ?_ ?_ ?_ ?_).exists
    · intro a b; rw [← hD']; simp [mul_add]
    · intro a b; rw [← hD']; simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]; ring
    · intro c0
      rw [← hD']
      have := D'.map_algebraMap c0
      rw [Hironaka.algebraMap_sectionsAlgebra] at this
      simp [this]
    · intro a _
      rw [hV'e]
      exact Ideal.mem_span_singleton'.mpr ⟨ψ (d l a), mul_comm _ _⟩
  choose Dl hDlder hDlval using hDl
  have hex := existsUnique_lift_blowupSectionsLift hπ η hpres U V' hV'U
  have hGder : (letI := Hironaka.sectionsAlgebra k (π ≫ p) V'.1
      ∃ D' : Derivation k Γ(X₁, V'.1) Γ(X₁, V'.1), ⇑D' = fun s => ∑ l, c l * Dl l s) := by
    letI := Hironaka.sectionsAlgebra k (π ≫ p) V'.1
    choose D' hD' using hDlder
    refine ⟨∑ l, c l • D' l, ?_⟩
    funext s
    have h1 : ⇑(∑ l, c l • D' l) = ∑ l, ⇑(c l • D' l) :=
      map_sum (Derivation.coeFnAddMonoidHom (R := k)) _ _
    rw [h1, Finset.sum_apply]
    simp [hD']
  have heq : η'.der V' = fun s => ∑ l, c l * Dl l s := by
    refine hex.unique ⟨η'.isDerivation V', fun a => hη' U V' hV'U a⟩ ⟨hGder, fun a => ?_⟩
    simp only [pullbackSectionsDerivation, hsum, map_sum, map_mul]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [← hce l, show Dl l ((π.appLE U.1 V'.1 hV'U).hom a) = e * ψ (d l a) from hDlval l a]; ring
  exact ⟨V', hxf, n, c, Dl, hcN, hDlder, fun s => by rw [heq]⟩

theorem maxContactPassesToControlledTransform : MaxContactPassesToControlledTransform.{u} := maxContactPassesToControlledTransform_of_existsUniqueDerGlueOfAffineBasis existsUniqueDerGlueOfAffineBasis

end Foliation.EquivariantResolution
