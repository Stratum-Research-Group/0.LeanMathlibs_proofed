import LargeCharacteristic.Descent.GenericWeightedProjection
import LargeCharacteristic.Descent.GenericInvAlpha
import LargeCharacteristic.Descent.GenericPsi
import LargeCharacteristic.Descent.GenericInitialSystem
import LargeCharacteristic.Descent.GenericInitialProof
import LargeCharacteristic.Descent.InvAtPrimeCompletion
import LargeCharacteristic.Descent.GenericPrimeR
import LargeCharacteristic.Invariant.AnyField
import LargeCharacteristic.LocalInvariant.Independence
import LargeCharacteristic.Descent.Completion
import LargeCharacteristic.Descent.LiftOptimal
import LargeCharacteristic.Descent.CompletionEquiv
import LargeCharacteristic.LocalInvariant.RingEquivTransport

noncomputable section

namespace LargeCharacteristic

namespace Descent

namespace GenericData

open IsLocalRing

universe u

variable {k : Type u} [Field k] {d : ℕ} {p : ℕ} [Fact p.Prime] [CharP k p]
  {B : Type u} [CommRing B] [IsNoetherianRing B] [Algebra k B] (D : GenericData B)

theorem genericInv_exists_alpha (hB : Algebra.FiniteType k B) [IsDomain B] [D.P.IsPrime]
    (hP : D.P.height = D.e) {ι : Type u} {b : ι → D.A} (hb : IsPBasis p b)
    (z : Ideal B) [z.IsPrime] (hz : D.P ≤ z) (hzE : EFTLocal k d (Localization.AtPrime z)) {f : ℕ}
    (a : Fin f → Localization.AtPrime z)
    (φ : MvPowerSeries (Fin D.e ⊕ Fin f) (ResidueField (Completion (Localization.AtPrime z))) →+*
      Completion (Localization.AtPrime z))
    (hφ : IsProjection (Completion (Localization.AtPrime z)) φ)
    (hY : ∀ j, φ (MvPowerSeries.X (Sum.inl j)) =
      algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))
        (algebraMap B (Localization.AtPrime z) (D.Y j)))
    (hu : ∀ t, φ (MvPowerSeries.X (Sum.inr t)) =
      algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z)) (a t))
    (hsurj : Function.Surjective (MvPolynomial.eval₂Hom φ fun i =>
      algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))
        (algebraMap B (Localization.AtPrime z) (D.x i)))) :
    ∃ α : D.A →+* MvPowerSeries (Fin f) (ResidueField (Completion (Localization.AtPrime z))),
      Function.Injective α ∧ ∀ b : B, φ (genericInitialLiftU _ D.e f (α (Ideal.Quotient.mk D.P b))) -
        algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))
          (algebraMap B (Localization.AtPrime z) b) ∈
        D.P.map ((algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))).comp
          (algebraMap B (Localization.AtPrime z))) := by
  exact genericInvAlpha_exists D z φ hφ hY hsurj

theorem genericInv_psi_isLocalCompletion (hB : Algebra.FiniteType k B) [IsDomain B] [D.P.IsPrime]
    (hP : D.P.height = D.e) {ι : Type u} {b : ι → D.A} (hb : IsPBasis p b)
    (z : Ideal B) [z.IsPrime] (hz : D.P ≤ z) (hzE : EFTLocal k d (Localization.AtPrime z)) {f : ℕ}
    (a : Fin f → Localization.AtPrime z)
    (φ : MvPowerSeries (Fin D.e ⊕ Fin f) (ResidueField (Completion (Localization.AtPrime z))) →+*
      Completion (Localization.AtPrime z))
    (hφ : IsProjection (Completion (Localization.AtPrime z)) φ)
    (hY : ∀ j, φ (MvPowerSeries.X (Sum.inl j)) =
      algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))
        (algebraMap B (Localization.AtPrime z) (D.Y j)))
    (hu : ∀ t, φ (MvPowerSeries.X (Sum.inr t)) =
      algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z)) (a t))
    (hsurj : Function.Surjective (MvPolynomial.eval₂Hom φ fun i =>
      algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))
        (algebraMap B (Localization.AtPrime z) (D.x i))))
    (α : D.A →+* MvPowerSeries (Fin f) (ResidueField (Completion (Localization.AtPrime z))))
    (hα : ∀ b : B, φ (genericInitialLiftU _ D.e f (α (Ideal.Quotient.mk D.P b))) -
      algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))
        (algebraMap B (Localization.AtPrime z) b) ∈
      D.P.map ((algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))).comp
        (algebraMap B (Localization.AtPrime z))))
    [(D.primeR z).IsPrime] :
    ∃ ψ : Localization.AtPrime (D.primeR z) →+*
        MvPowerSeries (Fin D.e ⊕ Fin f) (ResidueField (Completion (Localization.AtPrime z))),
      LocalInvariant.IsLocalCompletion ψ ∧
      ψ.comp (algebraMap D.polyRing (Localization.AtPrime (D.primeR z))) =
        MvPolynomial.eval₂Hom ((genericInitialLiftU _ D.e f).toRingHom.comp α)
          fun j => (MvPowerSeries.X (Sum.inl j) : MvPowerSeries (Fin D.e ⊕ Fin f) _) := by
  exact D.genericPsi_isLocalCompletion k p z hz φ hφ hY hsurj α hα

private theorem genericInv_monicSystem_ext {V : Type*} [CommRing V] {ι : Type*}
    (F G : MonicSystem V ι) (hd : F.deg = G.deg) (hf : ∀ i, F.f i = G.f i) : F = G := by
  cases F
  cases G
  simp only at hd hf
  subst hd
  congr
  funext i
  exact hf i

private theorem genericInv_charP_residue (k' : Type u) [Field k'] [CharP k' p] [Algebra k' B]
    [IsDomain B] (z : Ideal B) [z.IsPrime] :
    CharP (Localization.AtPrime z) p ∧
      CharP (ResidueField (Completion (Localization.AtPrime z))) p := by
  have hpB : ((p : ℕ) : B) = 0 := by
    rw [← map_natCast (algebraMap k' B), CharP.cast_eq_zero, map_zero]
  have hpO : ((p : ℕ) : Localization.AtPrime z) = 0 := by
    rw [← map_natCast (algebraMap B (Localization.AtPrime z)), hpB, map_zero]
  have : IsNoetherianRing (Localization.AtPrime z) :=
    IsLocalization.isNoetherianRing z.primeCompl (Localization.AtPrime z) inferInstance
  refine ⟨PBasisRegular.charP_of_cast_eq_zero hpO, PBasisRegular.charP_of_cast_eq_zero ?_⟩
  rw [← map_natCast (residue (Completion (Localization.AtPrime z))),
    ← map_natCast (algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))),
    hpO, map_zero, map_zero]

theorem genericInv_chain (g : Gauge (d + 2)) (hg : g.Good p) (hB : Algebra.FiniteType k B)
    [IsDomain B] [D.P.IsPrime] (hP : D.P.height = D.e) [CharP D.A p] {ι : Type u} {b : ι → D.A}
    (hb : IsPBasis p b) (z : Ideal B) [z.IsPrime] (hz : D.P ≤ z)
    (hzE : EFTLocal k d (Localization.AtPrime z))
    [(D.primeR z).IsPrime] (hfin : letI := D.grAlgebra; Module.Finite D.polyRing D.gr)
    (F : MonicSystem D.polyRing (Fin D.m)) (hF : D.IsGrCharSystem hfin F) :
    ∃ (f : ℕ) (sys : MonicSystem (MvPowerSeries (Fin D.e ⊕ Fin f)
        (ResidueField (Completion (Localization.AtPrime z)))) (Fin D.m)),
      sys.Admissible 0 (Centre.standard (vertexWeightZero D.n D.N)
        (vertexWeightZero_nonneg D.n D.N)) ∧
      invAtPrime p (D.polyBasis b) (D.primeR z) F g =
        (sys.initialSystem (vertexWeightZero D.n D.N)).inv g ∧
      sys.inv g = inv g (Localization.AtPrime z) ∧
      ringKrullDim (Localization.AtPrime z) = ((D.e + f : ℕ) : WithBot ℕ∞) ∧
      D.e + f ≤ d + 1 := by
  classical
  obtain ⟨f, a, -, hcore⟩ := genericProjection_core D k hP hb z hz
  obtain ⟨φ, hproj, hΦX, hsurj, hred, sys, hchar, hw, hadm⟩ :=
    hcore (Fin D.e ⊕ Fin f) (Equiv.refl _)
  have hY : ∀ j, φ (MvPowerSeries.X (Sum.inl j)) =
      algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))
        (algebraMap B (Localization.AtPrime z) (D.Y j)) := fun j => by
    rw [hΦX]
    rfl
  have hu : ∀ t, φ (MvPowerSeries.X (Sum.inr t)) =
      algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z)) (a t) := fun t => by
    rw [hΦX]
    rfl
  have hwv : (fun s : Fin D.e ⊕ Fin f => Sum.elim (fun j => (D.n j : ℝ) / D.N) (fun _ => (0 : ℝ))
      ((Equiv.refl (Fin D.e ⊕ Fin f)) s)) = vertexWeightZero D.n D.N := by
    funext s
    rcases s with j | t
    · simp [vertexWeightZero]
    · simp [vertexWeightZero]
  have hcentre : Centre.standard (k := ResidueField (Completion (Localization.AtPrime z)))
      (vertexWeightZero D.n D.N) (vertexWeightZero_nonneg D.n D.N) =
      Centre.standard _ hw := by
    congr 1
    exact hwv.symm
  have hadm' : sys.Admissible 0 (Centre.standard (vertexWeightZero D.n D.N)
      (vertexWeightZero_nonneg D.n D.N)) := by
    rw [hcentre]
    exact hadm
  obtain ⟨α, -, hα⟩ := genericInv_exists_alpha D hB hP hb z hz hzE a φ hproj hY hu hsurj
  obtain ⟨hdeg, hFf⟩ := genericInitialSystem_proof D hB hP hb z hz hzE a φ hproj hY hu hsurj sys hchar
    hadm' hfin F hF α hα
  obtain ⟨ψ, hψ, hψc⟩ := genericInv_psi_isLocalCompletion D hB hP hb z hz hzE a φ hproj hY hu hsurj α hα
  have hbR := D.genericPrimeR_polyBasis_isPBasis hb
  have h1 := invAtPrime_eq_inv_of_isLocalCompletion hbR (D.primeR z) F g hg ψ hψ
  rw [hψc] at h1
  have hsys : F.map (MvPolynomial.eval₂Hom ((genericInitialLiftU _ D.e f).toRingHom.comp α)
      fun j => (MvPowerSeries.X (Sum.inl j) : MvPowerSeries (Fin D.e ⊕ Fin f) _)) =
      sys.initialSystem (vertexWeightZero D.n D.N) :=
    genericInv_monicSystem_ext _ _ hdeg (fun i => hFf i)
  rw [hsys] at h1
  have : IsNoetherianRing (Localization.AtPrime z) :=
    IsLocalization.isNoetherianRing z.primeCompl (Localization.AtPrime z) inferInstance
  obtain ⟨hCharO, hCharK⟩ := genericInv_charP_residue (p := p) k z
  have hD := isClassDD_completion (O := Localization.AtPrime z) p hzE
  have hdimO : ringKrullDim (Localization.AtPrime z) ≤ ((d + 1 : ℕ) : WithBot ℕ∞) := hzE.dim_le
  have hdimDO : ringKrullDim (Completion (Localization.AtPrime z)) =
      ringKrullDim (Localization.AtPrime z) := completion_ringKrullDim (Localization.AtPrime z) p
  have hdimD : ringKrullDim (Completion (Localization.AtPrime z)) < ((d + 2 : ℕ) : WithBot ℕ∞) := by
    rw [hdimDO]
    refine lt_of_le_of_lt hdimO ?_
    exact_mod_cast (show d + 1 < d + 2 by omega)
  have hdimE : ringKrullDim (Localization.AtPrime z) = ((D.e + f : ℕ) : WithBot ℕ∞) := by
    letI := φ.toAlgebra
    have : Module.Finite (MvPowerSeries (Fin D.e ⊕ Fin f)
      (ResidueField (Completion (Localization.AtPrime z)))) (Completion (Localization.AtPrime z)) :=
      hproj.finite
    have : Algebra.IsIntegral (MvPowerSeries (Fin D.e ⊕ Fin f)
      (ResidueField (Completion (Localization.AtPrime z)))) (Completion (Localization.AtPrime z)) :=
      Algebra.IsIntegral.of_finite _ _
    have h1 := ringKrullDim_eq_of_isIntegral (A := MvPowerSeries (Fin D.e ⊕ Fin f)
      (ResidueField (Completion (Localization.AtPrime z))))
      (B := Completion (Localization.AtPrime z)) hproj.injective
    rw [ringKrullDim_mvPowerSeries, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      hdimDO] at h1
    exact h1.symm
  have hcard : D.e + f ≤ d + 1 := by
    have h2 := hdimE ▸ hdimO
    have h3 : ((D.e + f : ℕ) : ℕ∞) ≤ ((d + 1 : ℕ) : ℕ∞) := by exact_mod_cast h2
    exact_mod_cast h3
  exact ⟨f, sys, hadm', h1, (ClassDD.inv_eq_inv hD g hg hdimD hred hsurj hchar).symm, hdimE, hcard⟩

private theorem genericInv_rat (f : ℕ) (s : Fin D.e ⊕ Fin f) :
    ∃ q : ℚ, vertexWeightZero (f := f) D.n D.N s = q := by
  rcases s with j | t
  · exact ⟨(D.n j : ℚ) / D.N, rfl⟩
  · exact ⟨0, by simp [vertexWeightZero]⟩

theorem genericInv_invAtPrime_le (g : Gauge (d + 2)) (hg : g.Good p) (hB : Algebra.FiniteType k B)
    [IsDomain B] [D.P.IsPrime] (hP : D.P.height = D.e) [CharP D.A p] {ι : Type u} {b : ι → D.A}
    (hb : IsPBasis p b) (z : Ideal B) [z.IsPrime] (hz : D.P ≤ z)
    (hzE : EFTLocal k d (Localization.AtPrime z))
    [(D.primeR z).IsPrime] (hfin : letI := D.grAlgebra; Module.Finite D.polyRing D.gr)
    (F : MonicSystem D.polyRing (Fin D.m)) (hF : D.IsGrCharSystem hfin F) :
    invAtPrime p (D.polyBasis b) (D.primeR z) F g ≤ inv g (Localization.AtPrime z) := by
  obtain ⟨f, sys, hadm, h1, h2, -, hcard⟩ := genericInv_chain D g hg hB hP hb z hz hzE hfin F hF
  obtain ⟨-, hCharK⟩ := genericInv_charP_residue (p := p) k z
  have hcard' : Fintype.card (Fin D.e ⊕ Fin f) ≤ d + 2 := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  rw [h1, ← h2]
  exact sys.inv_initialSystem_le g hg hcard' (vertexWeightZero D.n D.N)
    (vertexWeightZero_nonneg D.n D.N) (genericInv_rat D f) hadm

private theorem genericInv_eftLocal_of_algEquiv {O O' : Type u} [CommRing O] [CommRing O']
    [Algebra k O] [Algebra k O'] (e : O ≃ₐ[k] O') (hO : EFTLocal k d O) : EFTLocal k d O' := by
  have := hO.isLocalRing
  have := hO.isDomain
  have := hO.essFiniteType
  have : Nontrivial O' := e.injective.nontrivial
  refine ⟨IsLocalRing.of_surjective' (e : O →+* O') e.surjective,
    MulEquiv.isDomain O e.symm.toMulEquiv, (Algebra.EssFiniteType.iff_of_algEquiv e).mp inferInstance,
    ?_, ?_⟩
  · rw [← ringKrullDim_eq_of_ringEquiv e.toRingEquiv]
    exact hO.dim_le
  · obtain ⟨s, hs⟩ := hO.infinite_field
    refine ⟨e s, fun g hg => ?_⟩
    rw [show Polynomial.aeval (e s) g = e (Polynomial.aeval s g) from
      Polynomial.aeval_algHom_apply e.toAlgHom s g]
    exact (hs g hg).map e

private theorem genericInv_psi_comp_equiv {N : ℕ} (g : Gauge N) {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (w : β → ℝ) : g.psi (w ∘ e) = g.psi w := by
  unfold Gauge.psi
  refine Equiv.iSup_congr (Equiv.embeddingCongr e (Equiv.refl _)) fun ι => ?_
  refine (Fintype.sum_equiv e (fun s => g.c (ι s) * (w ∘ e) s)
    (fun t => g.c ((Equiv.embeddingCongr e (Equiv.refl _) ι) t) * w t) fun s => ?_).symm
  simp [Equiv.embeddingCongr]

theorem genericInv_invAtPrime_eq (g : Gauge (d + 2)) (hg : g.Good p) (hB : Algebra.FiniteType k B)
    [IsDomain B] [D.P.IsPrime] (hP : D.P.height = D.e) [CharP D.A p] {ι : Type u} {b : ι → D.A}
    (hb : IsPBasis p b)
    (q : Ideal B) [q.IsPrime] (hq : D.P ≤ q) {O : Type u} [CommRing O] [IsLocalRing O]
    [IsNoetherianRing O] [Algebra k O] [Algebra B O] [IsScalarTower k B O]
    [IsLocalization.AtPrime O q] (hqE : EFTLocal k d O)
    (hlift : ∃ (f : ℕ) (u : Fin f → O),
      IsInvariantLift (mu O) (ideal g O) (centre g O) (fun i => algebraMap B O (D.x i))
        (fun j => algebraMap B O (D.Y j)) u (fun j => (D.n j : ℚ) / D.N))
    [(D.primeR q).IsPrime] (hfin : letI := D.grAlgebra; Module.Finite D.polyRing D.gr)
    (F : MonicSystem D.polyRing (Fin D.m)) (hF : D.IsGrCharSystem hfin F) :
    invAtPrime p (D.polyBasis b) (D.primeR q) F g = inv g O := by
  classical
  let eO : O ≃ₐ[B] Localization.AtPrime q :=
    IsLocalization.algEquiv q.primeCompl O (Localization.AtPrime q)
  have hqE' : EFTLocal k d (Localization.AtPrime q) :=
    genericInv_eftLocal_of_algEquiv (eO.restrictScalars k) hqE
  have : IsNoetherianRing (Localization.AtPrime q) :=
    IsLocalization.isNoetherianRing q.primeCompl (Localization.AtPrime q) inferInstance
  have hinvO : inv g (Localization.AtPrime q) = inv g O :=
    ClassDDTransport.inv_eq (CompletionEquiv.completionRingEquiv eO.toRingEquiv) g
  obtain ⟨f, sys, hadm, h1, h2, hdimE, hcard⟩ :=
    genericInv_chain D g hg hB hP hb q hq hqE' hfin F hF
  obtain ⟨-, hCharK⟩ := genericInv_charP_residue (p := p) k q
  obtain ⟨f', u, hL⟩ := hlift
  have hf' : f' = f := by
    have h3 : ringKrullDim O = ((D.e + f' : ℕ) : WithBot ℕ∞) := hL.2.2.2.1
    rw [ringKrullDim_eq_of_ringEquiv eO.toRingEquiv, hdimE] at h3
    have h4 : ((D.e + f : ℕ) : ℕ∞) = ((D.e + f' : ℕ) : ℕ∞) := by exact_mod_cast h3
    have h5 : D.e + f = D.e + f' := by exact_mod_cast h4
    omega
  subst hf'
  obtain ⟨F', σ', -, hw', -, hpsi⟩ := exists_optimal_weightedProjection_of_lift g hg hqE
    (fun i => algebraMap B O (D.x i)) (fun j => algebraMap B O (D.Y j)) u
    (fun j => (D.n j : ℚ) / D.N) hL
  have hwF : F'.w = vertexWeightZero D.n D.N ∘ σ' := by
    funext s
    rw [hw' s, Function.comp_apply]
    rcases σ' s with j | t
    · rfl
    · rfl
  have hcard' : Fintype.card (Fin D.e ⊕ Fin f') ≤ d + 2 := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  have hopt : sys.IsOptimal g 0 (Centre.standard (vertexWeightZero D.n D.N)
      (vertexWeightZero_nonneg D.n D.N)) := by
    refine ⟨hadm, ?_⟩
    show ENNReal.ofReal (g.psi (vertexWeightZero D.n D.N)) = sys.inv g
    rw [h2, hinvO, ← hpsi, hwF, genericInv_psi_comp_equiv]
  rw [h1, sys.inv_initialSystem g hg hcard' (vertexWeightZero D.n D.N)
    (vertexWeightZero_nonneg D.n D.N) hopt, h2, hinvO]

end GenericData

end Descent

end LargeCharacteristic

end
