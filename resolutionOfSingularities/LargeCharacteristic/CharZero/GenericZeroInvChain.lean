import LargeCharacteristic.CharZero.GenericZeroInvParts
import LargeCharacteristic.CharZero.GenericZeroInvInitial
import LargeCharacteristic.CharZero.GenericZeroProjection
import LargeCharacteristic.CharZero.ClassDDIndependence
import LargeCharacteristic.CharZero.ExcDescentLift
import LargeCharacteristic.CharZero.CompletionFacts
import LargeCharacteristic.Excellent.Descent.GenericInvAssembly

noncomputable section

namespace LargeCharacteristic.Excellent

namespace Descent

open LargeCharacteristic.Descent LargeCharacteristic.Descent.GenericData

open IsLocalRing

namespace GenericData

universe u

variable {k : Type u} [Field k] [CharZero k] {d : ℕ}
  {B : Type u} [CommRing B] [IsNoetherianRing B] [Algebra k B] (D : GenericData B)

private theorem genericZeroInv_monicSystem_ext {V : Type*} [CommRing V] {ι : Type*}
    (F G : MonicSystem V ι) (hd : F.deg = G.deg) (hf : ∀ i, F.f i = G.f i) : F = G := by
  cases F
  cases G
  simp only at hd hf
  subst hd
  congr
  funext i
  exact hf i

theorem genericZeroInv_chain (g : Gauge (d + 2)) (hg : LargeCharacteristic.CharZero.GoodLarge g) (hB : IsExcellentRing B)
    [IsDomain B] [D.P.IsPrime] (hP : D.P.height = D.e) (hA : IsRegularRing D.A)
    (z : Ideal B) [z.IsPrime] (hz : D.P ≤ z)
    (hzE : ExcLocal k d (Localization.AtPrime z))
    [(D.primeR z).IsPrime] (hfin : letI := D.grAlgebra; Module.Finite D.polyRing D.gr)
    (F : MonicSystem D.polyRing (Fin D.m)) (hF : D.IsGrCharSystem hfin F) :
    ∃ (f : ℕ) (sys : MonicSystem (MvPowerSeries (Fin D.e ⊕ Fin f)
        (ResidueField (Completion (Localization.AtPrime z)))) (Fin D.m)),
      sys.Admissible 0 (Centre.standard (vertexWeightZero D.n D.N)
        (vertexWeightZero_nonneg D.n D.N)) ∧
      excInvAtPrime F g (D.primeR z) =
        (sys.initialSystem (vertexWeightZero D.n D.N)).inv g ∧
      sys.inv g = inv g (Localization.AtPrime z) ∧
      ringKrullDim (Localization.AtPrime z) = ((D.e + f : ℕ) : WithBot ℕ∞) ∧
      D.e + f ≤ d + 1 := by
  classical
  obtain ⟨f, a, -, hcore⟩ := LargeCharacteristic.CharZero.genericZeroProjection_core D k hP hA z hz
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
  obtain ⟨α, -, hα⟩ := genericInv_exists_alpha D hB hP hA z hz hzE a φ hproj hY hu hsurj
  obtain ⟨hdeg, hFf⟩ := genericZeroInv_initialSystem D z hzE a φ hproj hY hu hsurj sys hchar
    hadm' hfin F hF α hα
  obtain ⟨ψ, hψ, hψc⟩ := genericZeroInv_psi_isLocalCompletion D z hz φ hproj hY hsurj α hα
  have h1 := genericInv_excInvAtPrime_eq F g (D.primeR z) ψ hψ
  rw [hψc] at h1
  have hsys : F.map (MvPolynomial.eval₂Hom ((genericInitialLiftU _ D.e f).toRingHom.comp α)
      fun j => (MvPowerSeries.X (Sum.inl j) : MvPowerSeries (Fin D.e ⊕ Fin f) _)) =
      sys.initialSystem (vertexWeightZero D.n D.N) :=
    genericZeroInv_monicSystem_ext _ _ hdeg (fun i => hFf i)
  rw [hsys] at h1
  have : IsNoetherianRing (Localization.AtPrime z) :=
    IsLocalization.isNoetherianRing z.primeCompl (Localization.AtPrime z) inferInstance
  have hD := LargeCharacteristic.CharZero.isClassDD_completion (O := Localization.AtPrime z) hzE
  haveI : CharZero (ResidueField (Completion (Localization.AtPrime z))) :=
    charZero_of_injective_ringHom ((residue (Completion (Localization.AtPrime z))).comp
      ((algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))).comp
        ((algebraMap B (Localization.AtPrime z)).comp (algebraMap k B)))).injective
  have hdimO : ringKrullDim (Localization.AtPrime z) ≤ ((d + 1 : ℕ) : WithBot ℕ∞) := hzE.dim_le
  have hdimDO : ringKrullDim (Completion (Localization.AtPrime z)) =
      ringKrullDim (Localization.AtPrime z) := LargeCharacteristic.CharZero.completion_ringKrullDim (Localization.AtPrime z)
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
  exact ⟨f, sys, hadm', h1, (LargeCharacteristic.CharZero.ClassDD.inv_eq_inv hD g hg hdimD hred hsurj hchar).symm, hdimE, hcard⟩

private theorem genericZeroInv_rat (f : ℕ) (s : Fin D.e ⊕ Fin f) :
    ∃ q : ℚ, vertexWeightZero (f := f) D.n D.N s = q := by
  rcases s with j | t
  · exact ⟨(D.n j : ℚ) / D.N, rfl⟩
  · exact ⟨0, by simp [vertexWeightZero]⟩

theorem genericZeroInv_le (g : Gauge (d + 2)) (hg : LargeCharacteristic.CharZero.GoodLarge g) (hB : IsExcellentRing B)
    [IsDomain B] [D.P.IsPrime] (hP : D.P.height = D.e) (hA : IsRegularRing D.A)
    (z : Ideal B) [z.IsPrime] (hz : D.P ≤ z)
    (hzE : ExcLocal k d (Localization.AtPrime z))
    [(D.primeR z).IsPrime] (hfin : letI := D.grAlgebra; Module.Finite D.polyRing D.gr)
    (F : MonicSystem D.polyRing (Fin D.m)) (hF : D.IsGrCharSystem hfin F) :
    excInvAtPrime F g (D.primeR z) ≤ inv g (Localization.AtPrime z) := by
  obtain ⟨f, sys, hadm, h1, h2, -, hcard⟩ := genericZeroInv_chain D g hg hB hP hA z hz hzE hfin F hF
  haveI : CharZero (ResidueField (Completion (Localization.AtPrime z))) :=
    charZero_of_injective_ringHom ((residue (Completion (Localization.AtPrime z))).comp
      ((algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))).comp
        ((algebraMap B (Localization.AtPrime z)).comp (algebraMap k B)))).injective
  have hcard' : Fintype.card (Fin D.e ⊕ Fin f) ≤ d + 2 := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  rw [h1, ← h2]
  exact LargeCharacteristic.CharZero.genericZeroInvInitial_inv_initialSystem_le sys g hg hcard' (vertexWeightZero D.n D.N)
    (vertexWeightZero_nonneg D.n D.N) (genericZeroInv_rat D f) hadm

private theorem genericZeroInv_excLocal_of_algEquiv {O O' : Type u} [CommRing O] [CommRing O']
    [Algebra k O] [Algebra k O'] (e : O ≃ₐ[k] O') (hO : ExcLocal k d O) : ExcLocal k d O' := by
  have := hO.isLocalRing
  have := hO.isDomain
  have : Nontrivial O' := e.injective.nontrivial
  refine ⟨IsLocalRing.of_surjective' (e : O →+* O') e.surjective,
    MulEquiv.isDomain O e.symm.toMulEquiv, isExcellentRing_of_ringEquiv e.toRingEquiv hO.excellent,
    ?_, ?_⟩
  · rw [← ringKrullDim_eq_of_ringEquiv e.toRingEquiv]
    exact hO.dim_le
  · obtain ⟨s, hs⟩ := hO.infinite_field
    refine ⟨e s, fun g hg => ?_⟩
    rw [show Polynomial.aeval (e s) g = e (Polynomial.aeval s g) from
      Polynomial.aeval_algHom_apply e.toAlgHom s g]
    exact (hs g hg).map e

private theorem genericZeroInv_psi_comp_equiv {N : ℕ} (g : Gauge N) {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (w : β → ℝ) : g.psi (w ∘ e) = g.psi w := by
  unfold Gauge.psi
  refine Equiv.iSup_congr (Equiv.embeddingCongr e (Equiv.refl _)) fun ι => ?_
  refine (Fintype.sum_equiv e (fun s => g.c (ι s) * (w ∘ e) s)
    (fun t => g.c ((Equiv.embeddingCongr e (Equiv.refl _) ι) t) * w t) fun s => ?_).symm
  simp [Equiv.embeddingCongr]

theorem genericZeroInv_eq (g : Gauge (d + 2)) (hg : LargeCharacteristic.CharZero.GoodLarge g) (hB : IsExcellentRing B)
    [IsDomain B] [D.P.IsPrime] (hP : D.P.height = D.e) (hA : IsRegularRing D.A)
    (q : Ideal B) [q.IsPrime] (hq : D.P ≤ q) {O : Type u} [CommRing O] [IsLocalRing O]
    [IsNoetherianRing O] [Algebra k O] [Algebra B O] [IsScalarTower k B O]
    [IsLocalization.AtPrime O q] (hqE : ExcLocal k d O)
    (hlift : ∃ (f : ℕ) (u : Fin f → O),
      IsInvariantLift (mu O) (ideal g O) (centre g O) (fun i => algebraMap B O (D.x i))
        (fun j => algebraMap B O (D.Y j)) u (fun j => (D.n j : ℚ) / D.N))
    [(D.primeR q).IsPrime] (hfin : letI := D.grAlgebra; Module.Finite D.polyRing D.gr)
    (F : MonicSystem D.polyRing (Fin D.m)) (hF : D.IsGrCharSystem hfin F) :
    excInvAtPrime F g (D.primeR q) = inv g O := by
  classical
  let eO : O ≃ₐ[B] Localization.AtPrime q :=
    IsLocalization.algEquiv q.primeCompl O (Localization.AtPrime q)
  have hqE' : ExcLocal k d (Localization.AtPrime q) :=
    genericZeroInv_excLocal_of_algEquiv (eO.restrictScalars k) hqE
  have : IsNoetherianRing (Localization.AtPrime q) :=
    IsLocalization.isNoetherianRing q.primeCompl (Localization.AtPrime q) inferInstance
  have hinvO : inv g (Localization.AtPrime q) = inv g O :=
    ClassDDTransport.inv_eq (CompletionEquiv.completionRingEquiv eO.toRingEquiv) g
  obtain ⟨f, sys, hadm, h1, h2, hdimE, hcard⟩ :=
    genericZeroInv_chain D g hg hB hP hA q hq hqE' hfin F hF
  haveI : CharZero (ResidueField (Completion (Localization.AtPrime q))) :=
    charZero_of_injective_ringHom ((residue (Completion (Localization.AtPrime q))).comp
      ((algebraMap (Localization.AtPrime q) (Completion (Localization.AtPrime q))).comp
        ((algebraMap B (Localization.AtPrime q)).comp (algebraMap k B)))).injective
  obtain ⟨f', u, hL⟩ := hlift
  have hf' : f' = f := by
    have h3 : ringKrullDim O = ((D.e + f' : ℕ) : WithBot ℕ∞) := hL.2.2.2.1
    rw [ringKrullDim_eq_of_ringEquiv eO.toRingEquiv, hdimE] at h3
    have h4 : ((D.e + f : ℕ) : ℕ∞) = ((D.e + f' : ℕ) : ℕ∞) := by exact_mod_cast h3
    have h5 : D.e + f = D.e + f' := by exact_mod_cast h4
    omega
  subst hf'
  obtain ⟨F', σ', -, hw', -, hpsi⟩ := LargeCharacteristic.CharZero.exists_optimal_weightedProjection_of_lift g hg hqE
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
    rw [h2, hinvO, ← hpsi, hwF, genericZeroInv_psi_comp_equiv]
  rw [h1, LargeCharacteristic.CharZero.MonicSystem.inv_initialSystem sys g hg hcard' (vertexWeightZero D.n D.N)
    (vertexWeightZero_nonneg D.n D.N) hopt, h2, hinvO]

end GenericData

end Descent

end LargeCharacteristic.Excellent

end
