import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.ColonSpanMapIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace HomogeneousColonIdeal

open IsLocalRing DirectSum

universe u

section
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {κ : Type u} [Field κ] (red : Λ →+* κ)
  (hsurj : Function.Surjective red) (hker : RingHom.ker red = maximalIdeal Λ)

noncomputable def liftResidueField {T : Type*} [CommRing T] (g : Λ →+* T) (hg : ∀ a ∈ maximalIdeal Λ, g a = 0) : κ →+* T :=
  (Ideal.Quotient.lift (RingHom.ker red) g (fun a ha => hg a (hker ▸ ha))).comp
    (RingHom.quotientKerEquivOfSurjective hsurj).symm.toRingHom

theorem liftResidueField_apply {T : Type*} [CommRing T] (g : Λ →+* T) (hg : ∀ a ∈ maximalIdeal Λ, g a = 0) (c : Λ) :
    liftResidueField red hsurj hker g hg (red c) = g c := by
  rw [liftResidueField, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingHom.quotientKerEquivOfSurjective_symm_apply, Ideal.Quotient.lift_mk]

end

section
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}

theorem exists_homogeneous_away_adjoin_eq_top (hW : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ)
    {A : Type u} [CommRing A] [IsDomain A] [Algebra Λ A] [Algebra.FiniteType Λ A] {M : Type*} [AddCommGroup M]
    [DecidableEq M] (𝒜 : M → Submodule Λ A) [GradedAlgebra 𝒜] (q : Ideal A) [q.IsPrime] (R0 : Type u) [CommRing R0]
    [Algebra A R0] [IsLocalization.AtPrime R0 q] (y : A) (dy : M) (hy : y ∈ 𝒜 dy)
    (hmax : ∀ a ∈ maximalIdeal Λ, algebraMap A R0 (algebraMap Λ A a) ∈ Ideal.span {algebraMap A R0 y}) :
    ∃ (h1 : A) (d1 : M), h1 ∈ 𝒜 d1 ∧ h1 ∉ q ∧
      ∃ (_ : Algebra κ (Localization.Away h1 ⧸ Ideal.span {algebraMap A (Localization.Away h1) y}))
        (_ : Algebra κ (R0 ⧸ Ideal.span {algebraMap A R0 y}))
        (CM : (Localization.Away h1 ⧸ Ideal.span {algebraMap A (Localization.Away h1) y}) →ₐ[κ]
          R0 ⧸ Ideal.span {algebraMap A R0 y}),
        (∀ b, CM (Ideal.Quotient.mk _ (algebraMap A _ b)) = Ideal.Quotient.mk _ (algebraMap A R0 b)) ∧
        (∀ c : Λ, algebraMap κ (Localization.Away h1 ⧸ Ideal.span {algebraMap A (Localization.Away h1) y}) (red c) =
          Ideal.Quotient.mk _ (algebraMap A _ (algebraMap Λ A c))) ∧
        ∃ (N : ℕ) (gA : Fin N → A) (wA : Fin N → M), (∀ i, gA i ∈ 𝒜 (wA i)) ∧
          Algebra.adjoin κ (insert (Ideal.Quotient.mk _ (IsLocalization.Away.invSelf h1))
            (Set.range fun i => Ideal.Quotient.mk (Ideal.span {algebraMap A (Localization.Away h1) y})
              (algebraMap A (Localization.Away h1) (gA i)))) = ⊤ := by
  classical
  haveI := hW.noeth
  obtain ⟨d1, h1, hh1, hh1q, hh1y⟩ := exists_homogeneous_not_mem_mul_maximalIdeal_mem_span 𝒜 q R0 hy hmax
  refine ⟨h1, d1, hh1, hh1q, ?_⟩
  set L := Localization.Away h1
  set gC : Λ →+* L ⧸ Ideal.span {algebraMap A L y} :=
    (Ideal.Quotient.mk _).comp ((algebraMap A L).comp (algebraMap Λ A)) with hgCdef
  have hinv : algebraMap A L h1 * IsLocalization.Away.invSelf h1 = 1 := IsLocalization.Away.mul_invSelf h1
  have hgC : ∀ a ∈ maximalIdeal Λ, gC a = 0 := by
    intro a ha
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (hh1y a ha)
    show Ideal.Quotient.mk _ (algebraMap A L (algebraMap Λ A a)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have e1 : algebraMap A L (algebraMap Λ A a) =
        (algebraMap A L c * IsLocalization.Away.invSelf h1) * algebraMap A L y := by
      calc algebraMap A L (algebraMap Λ A a)
          = algebraMap A L (algebraMap Λ A a) * (algebraMap A L h1 * IsLocalization.Away.invSelf h1) := by
            rw [hinv, mul_one]
        _ = algebraMap A L (h1 * algebraMap Λ A a) * IsLocalization.Away.invSelf h1 := by rw [map_mul]; ring
        _ = _ := by rw [← hc, map_mul]; ring
    rw [e1]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  set gR : Λ →+* R0 ⧸ Ideal.span {algebraMap A R0 y} :=
    (Ideal.Quotient.mk _).comp ((algebraMap A R0).comp (algebraMap Λ A)) with hgRdef
  have hgR : ∀ a ∈ maximalIdeal Λ, gR a = 0 := fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hmax a ha)
  letI iC : Algebra κ (L ⧸ Ideal.span {algebraMap A L y}) := (liftResidueField red hW.red_surj hW.red_ker gC hgC).toAlgebra
  letI iR : Algebra κ (R0 ⧸ Ideal.span {algebraMap A R0 y}) := (liftResidueField red hW.red_surj hW.red_ker gR hgR).toAlgebra
  have hκC : ∀ c : Λ, algebraMap κ (L ⧸ Ideal.span {algebraMap A L y}) (red c) =
      Ideal.Quotient.mk _ (algebraMap A L (algebraMap Λ A c)) := fun c => liftResidueField_apply red hW.red_surj hW.red_ker gC hgC c
  have hκR : ∀ c : Λ, algebraMap κ (R0 ⧸ Ideal.span {algebraMap A R0 y}) (red c) =
      Ideal.Quotient.mk _ (algebraMap A R0 (algebraMap Λ A c)) := fun c => liftResidueField_apply red hW.red_surj hW.red_ker gR hgR c
  have hu : IsUnit (algebraMap A R0 h1) := IsLocalization.map_units R0 (⟨h1, hh1q⟩ : q.primeCompl)
  set CMr : L ⧸ Ideal.span {algebraMap A L y} →+* R0 ⧸ Ideal.span {algebraMap A R0 y} :=
    Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (IsLocalization.Away.lift h1 hu)) (by
      intro c hc
      obtain ⟨c1, rfl⟩ := Ideal.mem_span_singleton'.mp hc
      rw [RingHom.comp_apply, map_mul, IsLocalization.Away.lift_eq, map_mul,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), mul_zero]) with hCMrdef
  have hCMr : ∀ b, CMr (Ideal.Quotient.mk _ (algebraMap A L b)) = Ideal.Quotient.mk _ (algebraMap A R0 b) := fun b => by
    rw [hCMrdef, Ideal.Quotient.lift_mk, RingHom.comp_apply, IsLocalization.Away.lift_eq]
  let CM : (L ⧸ Ideal.span {algebraMap A L y}) →ₐ[κ] R0 ⧸ Ideal.span {algebraMap A R0 y} :=
    { CMr with
      commutes' := fun c => by
        obtain ⟨c', rfl⟩ := hW.red_surj c
        show CMr (algebraMap κ _ (red c')) = algebraMap κ _ (red c')
        rw [hκC, hκR]; exact hCMr _ }
  refine ⟨iC, iR, CM, hCMr, hκC, ?_⟩
  obtain ⟨T, hT⟩ := Algebra.FiniteType.out (R := Λ) (A := A)
  set Tp : Finset (M × A) :=
    T.biUnion (fun a => (decompose 𝒜 a).support.image (fun l => (l, (decompose 𝒜 a l : A)))) with hTp
  have hTpmem : ∀ v ∈ Tp, v.2 ∈ 𝒜 v.1 := by
    intro v hv
    rw [hTp, Finset.mem_biUnion] at hv
    obtain ⟨a, -, hv⟩ := hv
    rw [Finset.mem_image] at hv
    obtain ⟨l, -, rfl⟩ := hv
    exact (decompose 𝒜 a l).2
  set eT := Tp.equivFin
  set gA : Fin Tp.card → A := fun i => (eT.symm i).1.2
  set wA : Fin Tp.card → M := fun i => (eT.symm i).1.1
  have hgA : ∀ i, gA i ∈ 𝒜 (wA i) := fun i => hTpmem _ (eT.symm i).2
  refine ⟨Tp.card, gA, wA, hgA, ?_⟩
  have hadjA : Algebra.adjoin Λ (Set.range gA) = ⊤ := by
    rw [eq_top_iff, ← hT, Algebra.adjoin_le_iff]
    intro a ha
    rw [← DirectSum.sum_support_decompose 𝒜 a]
    refine Subalgebra.sum_mem _ fun l hl => Algebra.subset_adjoin ⟨eT ⟨(l, (decompose 𝒜 a l : A)), ?_⟩, ?_⟩
    · rw [hTp, Finset.mem_biUnion]
      exact ⟨a, ha, Finset.mem_image_of_mem _ hl⟩
    · simp only [gA, Equiv.symm_apply_apply]
  set S' := Algebra.adjoin κ (insert (Ideal.Quotient.mk (Ideal.span {algebraMap A L y}) (IsLocalization.Away.invSelf h1))
    (Set.range fun i => Ideal.Quotient.mk (Ideal.span {algebraMap A L y}) (algebraMap A L (gA i)))) with hS'
  let Pa : Subalgebra Λ A :=
    { carrier := {a | Ideal.Quotient.mk (Ideal.span {algebraMap A L y}) (algebraMap A L a) ∈ S'}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_mul] at *; exact S'.mul_mem ha hb
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add] at *; exact S'.add_mem ha hb
      algebraMap_mem' := fun c => by
        show Ideal.Quotient.mk _ (algebraMap A L (algebraMap Λ A c)) ∈ S'
        rw [← hκC]; exact S'.algebraMap_mem _ }
  have hPa : ∀ a, Ideal.Quotient.mk (Ideal.span {algebraMap A L y}) (algebraMap A L a) ∈ S' := by
    intro a
    have hle : Algebra.adjoin Λ (Set.range gA) ≤ Pa := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
    have : a ∈ Pa := hle (hadjA ▸ Algebra.mem_top)
    exact this
  rw [eq_top_iff]
  intro z _
  obtain ⟨z', rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨n, a, hz⟩ := IsLocalization.Away.surj h1 z'
  have e2 : z' = algebraMap A L a * IsLocalization.Away.invSelf h1 ^ n := by
    rw [← hz, mul_assoc, ← mul_pow, hinv, one_pow, mul_one]
  rw [e2, map_mul, map_pow]
  exact S'.mul_mem (hPa a) (S'.pow_mem (Algebra.subset_adjoin (Set.mem_insert _ _)) n)

end

end HomogeneousColonIdeal
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
