import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.JetBasisChangeIdeal
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FrobeniusTruncationAndPresentation
open TensorProduct

universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness

noncomputable section

def powerAdjoinSubalgebra (k : Type u) [Field k] {B : Type u} [CommRing B] [Algebra k B] (IY : Ideal B) (q l : ℕ) (β : Fin l → B) :
    Subalgebra k (B ⧸ IY) :=
  Algebra.adjoin k (Set.range (fun x : B ⧸ IY => x ^ q) ∪ Set.range (fun i => Ideal.Quotient.mk IY (β i)))

def powerAdjoinSubalgebra.coordinate (k : Type u) [Field k] {B : Type u} [CommRing B] [Algebra k B] (IY : Ideal B) (q l : ℕ) (β : Fin l → B)
    (i : Fin l) : powerAdjoinSubalgebra k IY q l β :=
  ⟨Ideal.Quotient.mk IY (β i), Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)⟩

def FrobeniusTwistedEtaleChartsBasis : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (e m : ℕ), 0 < m → m ≤ p ^ e →
    ∀ (A : Type u) [CommRing A] [Algebra k A] [Algebra.FiniteType k A] (IS : Ideal A), IS.IsPrime →
    ∀ (d : ℕ) (t : Fin d → A),
      (MvPolynomial.aeval (R := k) (fun i => Ideal.Quotient.mk IS (t i))).toRingHom.Etale →
    ∀ (κ : powerSubalgebra k IS (p ^ e) →ₐ[k] A ⧸ IS ^ m),
      (∀ x : A, κ ⟨_, Rees.pow_mem_frobeniusPowerSubalgebra k IS (p ^ e) x⟩ = Ideal.Quotient.mk _ (x ^ (p ^ e))) →
    ∀ (B : Type u) [CommRing B] [Algebra k B] [Algebra.FiniteType k B] (a b : A →ₐ[k] B),
      IS.map a = IS.map b →
    ∀ (l : ℕ) (β : Fin l → B),
      (MvPolynomial.eval₂Hom (a : A →+* B) β).Etale → (MvPolynomial.eval₂Hom (b : A →+* B) β).Etale →
    ∀ (aM bM : A ⧸ IS ^ m →ₐ[k] B ⧸ (IS.map a) ^ m),
      (∀ x : A, aM (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (a x)) →
      (∀ x : A, bM (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (b x)) →
    ∃ (aT bT : powerSubalgebra k IS (p ^ e) →ₐ[k] powerAdjoinSubalgebra k (IS.map a) (p ^ e) l β)
      (can : powerAdjoinSubalgebra k (IS.map a) (p ^ e) l β →ₐ[k] B ⧸ (IS.map a) ^ m),
      (∀ x : A, (aT ⟨_, Rees.pow_mem_frobeniusPowerSubalgebra k IS (p ^ e) x⟩ : B ⧸ IS.map a) = Ideal.Quotient.mk _ (a x ^ (p ^ e))) ∧
      (∀ x : A, (bT ⟨_, Rees.pow_mem_frobeniusPowerSubalgebra k IS (p ^ e) x⟩ : B ⧸ IS.map a) = Ideal.Quotient.mk _ (b x ^ (p ^ e))) ∧
      (MvPolynomial.eval₂Hom (aT : powerSubalgebra k IS (p ^ e) →+* powerAdjoinSubalgebra k (IS.map a) (p ^ e) l β)
        (powerAdjoinSubalgebra.coordinate k (IS.map a) (p ^ e) l β)).Etale ∧
      (MvPolynomial.eval₂Hom (bT : powerSubalgebra k IS (p ^ e) →+* powerAdjoinSubalgebra k (IS.map a) (p ^ e) l β)
        (powerAdjoinSubalgebra.coordinate k (IS.map a) (p ^ e) l β)).Etale ∧
      can.comp aT = aM.comp κ ∧ can.comp bT = bM.comp κ ∧
      (∀ i, can (powerAdjoinSubalgebra.coordinate k (IS.map a) (p ^ e) l β i) = Ideal.Quotient.mk _ (β i)) ∧
      (∀ y : B, can ⟨Ideal.Quotient.mk _ y ^ (p ^ e), Algebra.subset_adjoin (Or.inl ⟨_, rfl⟩)⟩ =
        Ideal.Quotient.mk _ (y ^ (p ^ e))) ∧
      ∀ (N : ℕ) (c : Fin N → A ⧸ IS ^ m),
        (∀ z : A ⧸ IS ^ m, ∃! y : Fin N → powerSubalgebra k IS (p ^ e), z = ∑ j, κ (y j) * c j) →
        (∀ z : B ⧸ (IS.map a) ^ m, ∃! y : Fin N → powerAdjoinSubalgebra k (IS.map a) (p ^ e) l β, z = ∑ j, can (y j) * aM (c j)) ∧
        (∀ z : B ⧸ (IS.map a) ^ m, ∃! y : Fin N → powerAdjoinSubalgebra k (IS.map a) (p ^ e) l β, z = ∑ j, can (y j) * bM (c j))

def FrobeniusTwistedEtaleCharts : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (e m : ℕ), 0 < m → m ≤ p ^ e →
    ∀ (A : Type u) [CommRing A] [Algebra k A] [Algebra.FiniteType k A] (IS : Ideal A), IS.IsPrime →
    ∀ (d : ℕ) (t : Fin d → A),
      (MvPolynomial.aeval (R := k) (fun i => Ideal.Quotient.mk IS (t i))).toRingHom.Etale →
    ∀ (κ : powerSubalgebra k IS (p ^ e) →ₐ[k] A ⧸ IS ^ m),
      (∀ x : A, κ ⟨_, Rees.pow_mem_frobeniusPowerSubalgebra k IS (p ^ e) x⟩ = Ideal.Quotient.mk _ (x ^ (p ^ e))) →
    ∀ (B : Type u) [CommRing B] [Algebra k B] [Algebra.FiniteType k B] (a b : A →ₐ[k] B),
      IS.map a = IS.map b →
    ∀ (l : ℕ) (β : Fin l → B),
      (MvPolynomial.eval₂Hom (a : A →+* B) β).Etale → (MvPolynomial.eval₂Hom (b : A →+* B) β).Etale →
    ∀ (aM bM : A ⧸ IS ^ m →ₐ[k] B ⧸ (IS.map a) ^ m),
      (∀ x : A, aM (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (a x)) →
      (∀ x : A, bM (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (b x)) →
    ∃ (aT bT : powerSubalgebra k IS (p ^ e) →ₐ[k] powerAdjoinSubalgebra k (IS.map a) (p ^ e) l β)
      (can : powerAdjoinSubalgebra k (IS.map a) (p ^ e) l β →ₐ[k] B ⧸ (IS.map a) ^ m),
      (∀ x : A, (aT ⟨_, Rees.pow_mem_frobeniusPowerSubalgebra k IS (p ^ e) x⟩ : B ⧸ IS.map a) = Ideal.Quotient.mk _ (a x ^ (p ^ e))) ∧
      (∀ x : A, (bT ⟨_, Rees.pow_mem_frobeniusPowerSubalgebra k IS (p ^ e) x⟩ : B ⧸ IS.map a) = Ideal.Quotient.mk _ (b x ^ (p ^ e))) ∧
      (MvPolynomial.eval₂Hom (aT : powerSubalgebra k IS (p ^ e) →+* powerAdjoinSubalgebra k (IS.map a) (p ^ e) l β)
        (powerAdjoinSubalgebra.coordinate k (IS.map a) (p ^ e) l β)).Etale ∧
      (MvPolynomial.eval₂Hom (bT : powerSubalgebra k IS (p ^ e) →+* powerAdjoinSubalgebra k (IS.map a) (p ^ e) l β)
        (powerAdjoinSubalgebra.coordinate k (IS.map a) (p ^ e) l β)).Etale ∧
      can.comp aT = aM.comp κ ∧ can.comp bT = bM.comp κ ∧
      (∀ i, can (powerAdjoinSubalgebra.coordinate k (IS.map a) (p ^ e) l β i) = Ideal.Quotient.mk _ (β i)) ∧
      (∀ y : B, can ⟨Ideal.Quotient.mk _ y ^ (p ^ e), Algebra.subset_adjoin (Or.inl ⟨_, rfl⟩)⟩ =
        Ideal.Quotient.mk _ (y ^ (p ^ e))) ∧
      (letI : Algebra (powerSubalgebra k IS (p ^ e)) (A ⧸ IS ^ m) := κ.toRingHom.toAlgebra
       letI : Algebra (powerSubalgebra k IS (p ^ e)) (powerAdjoinSubalgebra k (IS.map a) (p ^ e) l β) := (aT : powerSubalgebra k IS (p ^ e) →+* _).toAlgebra
       letI : Algebra (powerSubalgebra k IS (p ^ e)) (B ⧸ (IS.map a) ^ m) := (aM.toRingHom.comp κ.toRingHom).toAlgebra
       ∀ (aMS : A ⧸ IS ^ m →ₐ[powerSubalgebra k IS (p ^ e)] B ⧸ (IS.map a) ^ m)
         (canS : powerAdjoinSubalgebra k (IS.map a) (p ^ e) l β →ₐ[powerSubalgebra k IS (p ^ e)] B ⧸ (IS.map a) ^ m),
         (∀ x, aMS x = aM x) → (∀ y, canS y = can y) →
         Function.Bijective (Algebra.TensorProduct.productMap aMS canS)) ∧
      (letI : Algebra (powerSubalgebra k IS (p ^ e)) (A ⧸ IS ^ m) := κ.toRingHom.toAlgebra
       letI : Algebra (powerSubalgebra k IS (p ^ e)) (powerAdjoinSubalgebra k (IS.map a) (p ^ e) l β) := (bT : powerSubalgebra k IS (p ^ e) →+* _).toAlgebra
       letI : Algebra (powerSubalgebra k IS (p ^ e)) (B ⧸ (IS.map a) ^ m) := (bM.toRingHom.comp κ.toRingHom).toAlgebra
       ∀ (bMS : A ⧸ IS ^ m →ₐ[powerSubalgebra k IS (p ^ e)] B ⧸ (IS.map a) ^ m)
         (canS : powerAdjoinSubalgebra k (IS.map a) (p ^ e) l β →ₐ[powerSubalgebra k IS (p ^ e)] B ⧸ (IS.map a) ^ m),
         (∀ x, bMS x = bM x) → (∀ y, canS y = can y) →
         Function.Bijective (Algebra.TensorProduct.productMap bMS canS))

def AdicLiftOfPoints : Prop :=
  ∀ (k R : Type u) [Field k] [CommRing R] [IsDomain R] [Algebra k R] (r : ℕ) (I : Ideal (FrameGroupoidRing k R r))
    (TY : Type u) [CommRing TY] [IsNoetherianRing TY] (l : ℕ) (aT bT : R →+* TY) (βT : Fin l → TY),
    (MvPolynomial.eval₂Hom aT βT).Etale → (MvPolynomial.eval₂Hom bT βT).Etale →
    ∀ (xT : FrameGroupoidRing k R r →+* TY), IsPointOf I xT → pointSource xT = aT → pointTarget xT = bT →
    ∀ (Λ : Type u) [CommRing Λ] (can : TY →+* Λ) (O : Type u) [CommRing O] [IsDomain O] (T : O),
      IsAdicComplete (Ideal.span {T}) O →
    ∀ (m : ℕ), 0 < m → ∀ (ρm : Λ →+* O ⧸ Ideal.span {T ^ m}) (σP : R →+* O) (βO : Fin l → O),
      (Ideal.Quotient.mk _).comp σP = (ρm.comp can).comp aT →
      (∀ i, Ideal.Quotient.mk _ (βO i) = ρm (can (βT i))) →
    ∃ ε : FrameGroupoidRing k R r →+* O, IsPointOf (separablePart k R r I) ε ∧ pointSource ε = σP ∧
      (Ideal.Quotient.mk _).comp (pointTarget ε) = (ρm.comp can).comp bT ∧
      (pointMatrix ε).map (Ideal.Quotient.mk (Ideal.span {T ^ m})) = (pointMatrix xT).map (ρm.comp can)

def ExistsCommonEtaleCoordinates : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (A B : Type u) [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    [Algebra.FiniteType k A] [Algebra.FiniteType k B] (a b : A →ₐ[k] B),
    (a : A →+* B).Smooth → (b : A →+* B).Smooth →
    ∀ (y : Ideal B) [y.IsPrime] (l : ℕ),
      (letI := (a : A →+* B).toAlgebra
       Module.finrank y.ResidueField (y.ResidueField ⊗[B] KaehlerDifferential A B) = l) →
      (letI := (b : A →+* B).toAlgebra
       Module.finrank y.ResidueField (y.ResidueField ⊗[B] KaehlerDifferential A B) = l) →
      (l = 0 ∨ Infinite y.ResidueField) →
    ∃ (β : Fin l → B) (h : B), h ∉ y ∧
      ((algebraMap B (Localization.Away h)).comp (MvPolynomial.eval₂Hom (a : A →+* B) β)).Etale ∧
      ((algebraMap B (Localization.Away h)).comp (MvPolynomial.eval₂Hom (b : A →+* B) β)).Etale

end

end Desingularization.FunctorialResolution.GroupoidSmoothness
