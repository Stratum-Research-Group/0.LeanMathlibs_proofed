import Desingularization.LogResolution.ThickLocalUniformization.PresentedFunctionComposition
import Desingularization.LogResolution.ThickLocalUniformization.LocalHenselizationDefs
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.SharpClosureMembership
open MvPolynomial

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.henselValues
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

section
variable {κ A : Type u} [Field κ] [CommRing A] [Algebra κ A] {I : Ideal A} {F : Type u} [NormedField F]
  [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F]

theorem closedUnderRingOperations (κ : Type u) [Field κ] [Algebra κ A] (I : Ideal A) : ClosedUnderRingOperations κ I (F := F) := closedUnderRingOperations_forall κ A F I

theorem isPresentedFunctionWithResidue_eval₂Hom {ι : Type u} (χ : (A →+* F) → κ →+* F) (hχ : ∀ c, IsPresentedFunctionWithResidue κ I (fun π => χ π c) (algebraMap κ A c))
    (f : ι → (A →+* F) → F) (a : ι → A) (hf : ∀ i, IsPresentedFunctionWithResidue κ I (f i) (a i)) (b : MvPolynomial ι κ) :
    IsPresentedFunctionWithResidue κ I (fun π => eval₂Hom (χ π) (fun i => f i π) b) (aeval a b) := by
  induction b using MvPolynomial.induction_on with
  | C c => simpa using hχ c
  | add p q hp hq => simpa using ((closedUnderRingOperations κ I).2.1 _ _ _ _ hp hq).1
  | mul_X p i hp => simpa using ((closedUnderRingOperations κ I).2.1 _ _ _ _ hp (hf i)).2.1

variable {p e : ℕ} [Fact p.Prime] [CharP κ p] (t : TaylorDatum κ p e)
include t

theorem isPresentedFunctionWithResidue_comp_eval₂Hom {ι : Type u} (χ : (A →+* F) → κ →+* F) (hχ : ∀ c, IsPresentedFunctionWithResidue κ I (fun π => χ π c) (algebraMap κ A c))
    (h3 : ∀ b, IsPresentedFunctionWithResidue κ I (fun π => χ π (t.s b) - π (algebraMap κ A (t.s b))) 0)
    (h4 : ∀ π, IsAdmissible I π → IsTwist t (π.comp (algebraMap κ A)) (fun b => χ π (t.s b) - π (algebraMap κ A (t.s b))) (χ π))
    (f : ι → (A →+* F) → F) (a : ι → A) (hf : ∀ i, IsPresentedFunctionWithResidue κ I (f i) (a i)) (J : Ideal (MvPolynomial ι κ))
    (hJ : ∀ b ∈ J, aeval a b ∈ I) (g : (MvPolynomial ι κ →+* F) → F) (b : MvPolynomial ι κ) (hg : IsPresentedFunctionWithResidue κ J g b) :
    IsPresentedFunctionWithResidue κ I (fun π => g (eval₂Hom (χ π) fun i => f i π)) (aeval a b) := by
  have hT : ∀ π, (eval₂Hom (χ π) fun i => f i π).comp (algebraMap κ (MvPolynomial ι κ)) = χ π := fun π => by
    ext c; simp
  have hT' : ∀ π c, (eval₂Hom (χ π) fun i => f i π) (algebraMap κ (MvPolynomial ι κ) c) = χ π c := fun π c => by simp
  refine (henselPullbackClosed_forall κ t A F I (MvPolynomial ι κ) J (fun π => eval₂Hom (χ π) fun i => f i π)
    ((Ideal.Quotient.mk I).comp (aeval a).toRingHom) (fun b' a' h => ?_) (fun b' hb' => ?_) (fun b' => ?_)
    (fun π hπ => ?_)).2 g b _ hg rfl
  · exact (closedUnderRingOperations κ I).2.2.1 _ _ _ (isPresentedFunctionWithResidue_eval₂Hom χ hχ f a hf b') (Ideal.Quotient.eq.1 h.symm)
  · exact Ideal.Quotient.eq_zero_iff_mem.2 (hJ b' hb')
  · simp only [hT']; exact h3 b'
  · simp only [hT', hT]; exact h4 π hπ

theorem isPresentedFunctionWithResidue_tsum {N : ℕ} (g : Fin N → (A →+* F) → F) (a : Fin N → A) (ha : ∀ i, a i ∈ I)
    (hg : ∀ i, IsPresentedFunctionWithResidue κ I (g i) (a i)) (ψ : MvPowerSeries (Fin N) κ) :
    IsPresentedFunctionWithResidue κ I (fun π => ∑' d : Fin N →₀ ℕ, π (algebraMap κ A (ψ d)) * ∏ i, g i π ^ d i) (algebraMap κ A (ψ 0)) := by
  classical
  let B := MvPolynomial (ULift.{u} (Fin N)) κ
  let J : Ideal B := I.comap (aeval fun i => a i.down : B →ₐ[κ] A).toRingHom
  let P : ImplicitPresentation κ J :=
    { m := N, r := 0, n := fun l => l.elim0, arg := fun l => l.elim0, φ := fun l => l.elim0
      G := fun j => X (Sum.inl j) - C (X ⟨j⟩), y₀ := fun j => X ⟨j⟩, harg := fun l => l.elim0
      hG := fun j => by simp
      hJ := ⟨1, by
        have : (Matrix.of fun (j b : Fin N) => aeval (R := B) (Sum.elim (fun j : Fin N => (X ⟨j⟩ : B))
            fun l : Fin 0 => algebraMap κ B ((l.elim0 : MvPowerSeries (Fin (l.elim0 : ℕ)) κ) 0))
            (pderiv (Sum.inl b) (X (Sum.inl j) - C (X ⟨j⟩) : MvPolynomial (Fin N ⊕ Fin 0) B))) = 1 := by
          ext1 j b; simp [Pi.single_apply, Matrix.one_apply, pderiv_X, eq_comm]
        simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, one_mul]
        rw [this]; simp⟩ }
  have h1 := PolynomialPresentations.isPresentedFunctionWithResidue_of_tsum (F := F) P (fun i => i) (fun i => by
      show (aeval fun i : ULift.{u} (Fin N) => a i.down : B →ₐ[κ] A) (X ⟨i⟩) ∈ I
      rw [aeval_X]; exact ha i) ψ
    (fun ρ => ∑' d : Fin N →₀ ℕ, ρ (algebraMap κ B (ψ d)) * ∏ i, ρ (X ⟨i⟩) ^ d i) (fun ρ _ y hy => by
      have : ∀ i, y i = ρ (X ⟨i⟩) := fun i => by have := hy.1 i; simpa [P, sub_eq_zero] using this
      exact tsum_congr fun d => congrArg _ (Finset.prod_congr rfl fun i _ => by rw [← this i]))
  have h2 := isPresentedFunctionWithResidue_comp_eval₂Hom t (fun π => π.comp (algebraMap κ A)) (fun c => (closedUnderRingOperations κ I).1 _)
    (fun b => by simpa using (closedUnderRingOperations (F := F) κ I).1 0) (fun π _ => ⟨fun b => by simp, 0, zero_lt_one, fun c => by simp⟩)
    (fun i : ULift.{u} (Fin N) => g i.down) (fun i => a i.down) (fun i => hg i.down) J (fun b hb => hb) _ _ h1
  simpa [B] using h2
end

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {κ : Subfield Ω} {R : Subring Ω}

theorem norm_sub_le_max (x y : Ω) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max x (-y)

theorem mem_normLtOneIdeal_iff (hR : ∀ x ∈ R, ‖x‖ ≤ 1) (a : R) : a ∈ normLtOneIdeal R ↔ ‖(a : Ω)‖ < 1 :=
  ⟨fun h => (Ideal.span_le (I := Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.CompositeJacobian.normLtOneIdeal R hR)).2 (fun _ hx => hx) h, fun h => Ideal.subset_span h⟩

theorem isAdmissible_normLtOneIdeal_subtype (hR : ∀ x ∈ R, ‖x‖ ≤ 1) : IsAdmissible (normLtOneIdeal R) R.subtype := ⟨fun a => hR a a.2, fun a h => (mem_normLtOneIdeal_iff hR a).1 h⟩

theorem isAdmissible_normLtOneIdeal_iff_isPoint (hR : ∀ x ∈ R, ‖x‖ ≤ 1) (π : R →+* Ω) : IsAdmissible (normLtOneIdeal R) π ↔ IsPoint R π :=
  ⟨fun h f => ⟨h.1 f, fun hf => h.2 f ((mem_normLtOneIdeal_iff hR f).2 hf)⟩, fun h => ⟨fun f => (h f).1, fun f hf => (h f).2 ((mem_normLtOneIdeal_iff hR f).1 hf)⟩⟩

variable [CompleteSpace Ω] [IsAlgClosed Ω]

theorem norm_le_one_and_exists_close_of_mem (hR : ∀ x ∈ R, ‖x‖ ≤ 1) {x : Ω} (hx : x ∈ henselValues κ R) : ‖x‖ ≤ 1 ∧ ∃ a ∈ R, ‖x - a‖ < 1 := by
  obtain ⟨h, f, a, hf, rfl⟩ := hx
  letI := algebraOfLE h
  have := (henselValues.closedUnderRingOperations κ (normLtOneIdeal R)).2.2.2.2.1 f a hf _ (isAdmissible_normLtOneIdeal_subtype hR)
  exact ⟨this.2, a, a.2, this.1⟩

def subring (κ : Subfield Ω) (R : Subring Ω) (h : κ.toSubring ≤ R) : Subring Ω where
  carrier := henselValues κ R
  one_mem' := by letI := algebraOfLE h; exact ⟨h, _, 1, (henselValues.closedUnderRingOperations κ (normLtOneIdeal R)).1 1, rfl⟩
  zero_mem' := by letI := algebraOfLE h; exact ⟨h, _, 0, (henselValues.closedUnderRingOperations κ (normLtOneIdeal R)).1 0, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨_, f, a, hf, rfl⟩ ⟨_, g, b, hg, rfl⟩
    letI := algebraOfLE h; exact ⟨h, _, _, ((henselValues.closedUnderRingOperations κ (normLtOneIdeal R)).2.1 f g a b hf hg).2.1, rfl⟩
  add_mem' := by
    rintro _ _ ⟨_, f, a, hf, rfl⟩ ⟨_, g, b, hg, rfl⟩
    letI := algebraOfLE h; exact ⟨h, _, _, ((henselValues.closedUnderRingOperations κ (normLtOneIdeal R)).2.1 f g a b hf hg).1, rfl⟩
  neg_mem' := by
    rintro _ ⟨_, f, a, hf, rfl⟩
    letI := algebraOfLE h; exact ⟨h, _, _, ((henselValues.closedUnderRingOperations κ (normLtOneIdeal R)).2.1 f f a a hf hf).2.2, rfl⟩

theorem le_subring (h : κ.toSubring ≤ R) : R ≤ subring κ R h := fun x hx => by
  letI := algebraOfLE h; exact ⟨h, _, ⟨x, hx⟩, (henselValues.closedUnderRingOperations κ (normLtOneIdeal R)).1 _, rfl⟩

omit [CompleteSpace Ω] [IsAlgClosed Ω] in
theorem norm_eq_one_of_norm_sub_lt_one {x a : Ω} (hx : ‖x‖ = 1) (h : ‖x - a‖ < 1) : ‖a‖ = 1 := by
  have h1 := norm_sub_le_max x (x - a)
  have h2 := IsUltrametricDist.norm_add_le_max (x - a) a
  rw [sub_sub_cancel, hx, max_eq_left h.le] at h1
  rw [sub_add_cancel, hx] at h2
  exact le_antisymm h1 ((le_max_iff.1 h2).resolve_left (not_le.2 h))

theorem isValuationLocal_subring (hR : IsValuationLocal R) (h : κ.toSubring ≤ R) : IsValuationLocal (subring κ R h) := by
  refine ⟨fun x hx => (norm_le_one_and_exists_close_of_mem hR.le hx).1, ?_⟩
  rintro _ ⟨_, f, a, hf, rfl⟩ h1
  letI := algebraOfLE h
  have h2 := ((henselValues.closedUnderRingOperations κ (normLtOneIdeal R)).2.2.2.2.1 f a hf _ (isAdmissible_normLtOneIdeal_subtype hR.le)).1
  have ha : ‖(a : Ω)‖ = 1 := norm_eq_one_of_norm_sub_lt_one h1 h2
  have h0 : (a : Ω) ≠ 0 := by rintro h0; simp [h0] at ha
  refine ⟨h, _, ⟨_, hR.inv a a.2 ha⟩, (henselValues.closedUnderRingOperations κ (normLtOneIdeal R)).2.2.2.2.2 f a _ hf ?_, rfl⟩
  have : (⟨_, hR.inv a a.2 ha⟩ * a - 1 : R) = 0 := Subtype.ext (by simp [h0])
  rw [this]; exact zero_mem _

omit [IsAlgClosed Ω] in
theorem henselValues_subset_sharpClosure (hR : ∀ x ∈ R, ‖x‖ ≤ 1) (L : Subfield Ω) (hL : ∀ x ∈ R, x ∈ L) : henselValues κ R ⊆ sharpClosure κ L := by
  rintro _ ⟨h, f, a, hf, rfl⟩
  letI := algebraOfLE h
  exact Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.CompositeJacobian.apply_subtype_mem_sharpClosure κ L R (fun _ => rfl) hL hR _ (fun a ha => (mem_normLtOneIdeal_iff hR a).1 ha) f a hf

omit [IsAlgClosed Ω] in
theorem henselValues_subset_closure (hR : ∀ x ∈ R, ‖x‖ ≤ 1) (L : Subfield Ω) (hL : ∀ x ∈ R, x ∈ L) : henselValues κ R ⊆ closure (L : Set Ω) := by
  intro x hx
  obtain ⟨S, y, j, hy, rfl⟩ := henselValues_subset_sharpClosure hR L hL hx
  exact hy.1 j

omit [IsAlgClosed Ω] [CompleteSpace Ω] [IsUltrametricDist Ω] in
theorem henselValues_mono {R' : Subring Ω} (hRR : R ≤ R') : henselValues κ R ⊆ henselValues κ R' := by
  rintro _ ⟨h, f, a, hf, rfl⟩
  letI := algebraOfLE h; letI := algebraOfLE (h.trans hRR)
  refine ⟨h.trans hRR, _, _, isPresentedFunctionWithResidue_comp (RingHom.id κ) (Subring.inclusion hRR) (fun _ => rfl) (fun b hb => ?_) hf, rfl⟩
  exact (Ideal.span_le (I := (normLtOneIdeal R').comap (Subring.inclusion hRR))).2
    (fun x hx => Ideal.subset_span (s := {x : R' | ‖(x : Ω)‖ < 1}) hx) hb

omit [IsAlgClosed Ω] in
theorem image_henselValues_subset (hR : ∀ x ∈ R, ‖x‖ ≤ 1) (g : Ω →+* Ω) (hg : ∀ x, ‖g x‖ = ‖x‖) {κ' : Subfield Ω} {R' : Subring Ω}
    (hκ : ∀ c ∈ κ, g c ∈ κ') (hRR : ∀ x ∈ R, g x ∈ R') (h' : κ'.toSubring ≤ R') : g '' henselValues κ R ⊆ henselValues κ' R' := by
  rintro _ ⟨_, ⟨h, f, a, hf, rfl⟩, rfl⟩
  letI := algebraOfLE h; letI := algebraOfLE h'
  let α : R →+* R' := (g.comp R.subtype).codRestrict R' fun x => hRR x x.2
  let e : κ →+* κ' := (g.comp κ.subtype).codRestrict κ' fun c => hκ c c.2
  refine ⟨h', _, _, isPresentedFunctionWithResidue_comp (I' := normLtOneIdeal R') e α (fun _ => rfl) (fun b hb => Ideal.subset_span ?_) hf, ?_⟩
  · show ‖g b‖ < 1; rw [hg]; exact (mem_normLtOneIdeal_iff hR b).1 hb
  · exact (apply_comp_isometry_eq g hg hf _ (isAdmissible_normLtOneIdeal_subtype hR)).symm

variable {p e : ℕ} [Fact p.Prime] [CharP κ p] (t : TaylorDatum κ p e)

theorem apply_mem_of_isPresentedFunctionWithResidue (hR : ∀ x ∈ R, ‖x‖ ≤ 1) (h : κ.toSubring ≤ R) {A : Type u} [CommRing A] [Algebra κ A] {I : Ideal A}
    {f : (A →+* Ω) → Ω} {a₀ : A} (hf : IsPresentedFunctionWithResidue κ I f a₀) (π : A →+* Ω) (hπ : ∀ z, π z ∈ henselValues κ R) (hI : ∀ z ∈ I, ‖π z‖ < 1)
    (hl : IsSmallTwistWithin t (henselValues κ R) (π.comp (algebraMap κ A))) : f π ∈ henselValues κ R := by
  classical
  letI := algebraOfLE h
  have hL := henselValues.closedUnderRingOperations (F := Ω) κ (normLtOneIdeal R)
  have hA := isAdmissible_normLtOneIdeal_subtype hR
  obtain ⟨σ, hσ, htw⟩ := hl
  have h0 : ∀ b, ∃ g, IsPresentedFunctionWithResidue κ (normLtOneIdeal R) g 0 ∧ σ b = g R.subtype := fun b => by
    obtain ⟨⟨_, g, a, hg, e1⟩, h1⟩ := hσ b
    refine ⟨g, hL.2.2.1 g a 0 hg ?_, e1⟩
    have h2 := (hL.2.2.2.2.1 g a hg _ hA).1
    rw [← e1] at h2
    rw [sub_zero, mem_normLtOneIdeal_iff hR]
    have : (a : Ω) = σ b - (σ b - R.subtype a) := by simp
    rw [this]; exact (norm_sub_le_max _ _).trans_lt (max_lt h1 h2)
  choose g hg hgσ using h0
  have hgs : ∀ ρ, IsAdmissible (normLtOneIdeal R) ρ → ∀ b, ‖g b ρ‖ < 1 := fun ρ hρ b => by simpa using (hL.2.2.2.2.1 _ _ (hg b) ρ hρ).1
  let χ : (R →+* Ω) → κ →+* Ω := fun ρ => if hρ : IsAdmissible (normLtOneIdeal R) ρ then
    (twistExistsUnique t Ω (ρ.comp (algebraMap κ R)) (fun b => g b ρ) (fun _ => hρ.1 _) (hgs ρ hρ)).exists.choose
    else ρ.comp (algebraMap κ R)
  have hχ : ∀ ρ, IsAdmissible (normLtOneIdeal R) ρ → IsTwist t (ρ.comp (algebraMap κ R)) (fun b => g b ρ) (χ ρ) := fun ρ hρ => by
    simp only [χ, dif_pos hρ]; exact Exists.choose_spec _
  have hs : ∀ ρ, IsAdmissible (normLtOneIdeal R) ρ → ∀ b, χ ρ (t.s b) - ρ (algebraMap κ R (t.s b)) = g b ρ := fun ρ hρ b => by
    rw [(hχ ρ hρ).1 b]; simp
  choose _ fa ra hfa hv using hπ
  have hχi : χ R.subtype = π.comp (algebraMap κ A) :=
    (twistExistsUnique t Ω κ.subtype σ (fun c => hR _ (h c.2)) (fun b => (hσ b).2)).unique
      (by have := hχ _ hA; rwa [show (fun b => g b R.subtype) = σ from funext fun b => (hgσ b).symm] at this) htw
  let ev : MvPolynomial A κ →+* A := (aeval (R := κ) id).toRingHom
  have hT : (eval₂Hom (χ R.subtype) fun a => fa a R.subtype) = π.comp ev := by
    refine ringHom_ext (fun c => ?_) fun a => ?_
    · simp [ev, hχi]
    · simp [ev, hv a]
  have hπA : IsAdmissible I π := ⟨fun a => by rw [hv a]; exact (hL.2.2.2.2.1 _ _ (hfa a) _ hA).2, hI⟩
  obtain ⟨f', hf', hff⟩ := exists_isPresentedFunctionWithResidue_comap ev (fun a => ⟨X a, by simp [ev]⟩) (fun c => by simp [ev]) hf (X a₀) (by simp [ev])
  have hχc : ∀ c, IsPresentedFunctionWithResidue κ (normLtOneIdeal R) (fun ρ => χ ρ c) (algebraMap κ R c) := fun c => by
    have := isPresentedFunctionWithResidue_tsum t g (fun _ => 0) (fun _ => zero_mem _) hg (t.T c)
    rw [t.const] at this
    exact hL.2.2.2.1 _ _ _ this fun ρ hρ => apply_eq_tsum_taylorMap_of_isTwist t _ (fun _ => hρ.1 _) _ (hgs ρ hρ) _ (hχ ρ hρ) c
  have key := isPresentedFunctionWithResidue_comp_eval₂Hom t χ hχc (fun b => hL.2.2.2.1 _ _ _ (hg b) fun ρ hρ => hs ρ hρ b)
    (fun ρ hρ => by rw [show (fun b => χ ρ (t.s b) - ρ (algebraMap κ R (t.s b))) = fun b => g b ρ from funext (hs ρ hρ)]
                    exact hχ ρ hρ) fa ra hfa (I.comap ev) (fun b hb => ?_) f' _ hf'
  · exact ⟨h, _, _, key, by show f π = f' _; rw [hT, hff π hπA]⟩
  · have h2 := (hL.2.2.2.2.1 _ _ (isPresentedFunctionWithResidue_eval₂Hom χ hχc fa ra hfa b) _ hA).1
    rw [hT] at h2
    have h1 : ‖π (ev b)‖ < 1 := hI _ hb
    rw [mem_normLtOneIdeal_iff hR]
    have : ((aeval ra b : R) : Ω) = π (ev b) - ((π.comp ev) b - R.subtype (aeval ra b)) := by
      rw [RingHom.comp_apply, sub_sub_cancel]; rfl
    rw [this]; exact (norm_sub_le_max _ _).trans_lt (max_lt h1 h2)

omit [IsUltrametricDist Ω] [CompleteSpace Ω] [IsAlgClosed Ω] [Fact p.Prime] [CharP κ p] in
theorem isSmallTwistWithin_subtype {S : Set Ω} (h0 : (0 : Ω) ∈ S) : IsSmallTwistWithin t S κ.subtype :=
  ⟨fun _ => 0, fun _ => ⟨h0, by simp⟩, fun _ => by simp, 0, zero_lt_one, fun _ => by simp⟩

include t in
theorem henselValues_subset_of_subset (hR : ∀ x ∈ R, ‖x‖ ≤ 1) (h : κ.toSubring ≤ R) {R' : Subring Ω} (hR' : (R' : Set Ω) ⊆ henselValues κ R) :
    henselValues κ R' ⊆ henselValues κ R := by
  rintro _ ⟨h', f, a, hf, rfl⟩
  letI := algebraOfLE h'
  exact apply_mem_of_isPresentedFunctionWithResidue t hR h hf _ (fun z => hR' z.2) (fun z hz => (mem_normLtOneIdeal_iff (fun x hx => (norm_le_one_and_exists_close_of_mem hR (hR' hx)).1) z).1 hz)
    (isSmallTwistWithin_subtype t (subring κ R h).zero_mem)

theorem henselValues_subset_of_isSmallTwistWithin (hR : ∀ x ∈ R, ‖x‖ ≤ 1) (h : κ.toSubring ≤ R) {κ' : Subfield Ω} (lam : κ ≃+* κ')
    (hl : IsSmallTwistWithin t (henselValues κ R) (κ'.subtype.comp lam.toRingHom)) {R' : Subring Ω} (hR' : (R' : Set Ω) ⊆ henselValues κ R) :
    henselValues κ' R' ⊆ henselValues κ R := by
  rintro _ ⟨h', f, a, hf, rfl⟩
  letI := algebraOfLE h'
  letI : Algebra κ R' := ((algebraMap κ' R').comp lam.toRingHom).toAlgebra
  have hf' := isPresentedFunctionWithResidue_comp (κ' := κ) (I' := normLtOneIdeal R') lam.symm.toRingHom (RingHom.id R') (fun c => by
    show _ = algebraMap κ' R' (lam (lam.symm c)); simp) (fun _ hb => hb) hf
  exact apply_mem_of_isPresentedFunctionWithResidue t hR h hf' R'.subtype (fun z => hR' z.2)
    (fun z hz => (mem_normLtOneIdeal_iff (fun x hx => (norm_le_one_and_exists_close_of_mem hR (hR' hx)).1) z).1 hz) hl

end Desingularization.LogResolution.ThickLocalUniformization.henselValues
