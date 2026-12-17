import Foliation.AllRanks.Local.LieAlgebroid.NormalModules
import Foliation.AllRanks.Local.TerminalCase.GaloisStableLatticeBasis
import Foliation.Curves.Local.ThickTowers.DerivationsOnAlgebraicExtensions
import Foliation.Curves.Local.ThickTowers.GaloisConjugateBasisFields

universe u

namespace Foliation.AllRanks.Local.LieAlgebroid
open Curves.Local.Derivations Curves.Local.ThickTowers Curves.Local.NormalModule Statement.RationalCharts Slicing LieAlgebroid Splitting Matrix

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem derivation_rootOfUnity_eq_zero [CharZero Ω] (D : Derivation k Ω Ω) {ζ : Ω} {n : ℕ} (hn : n ≠ 0) (hζ : ζ ^ n = 1) : D ζ = 0 := by
  have h0 : ζ ≠ 0 := by rintro rfl; rw [zero_pow hn] at hζ; exact zero_ne_one hζ
  have h1 := D.leibniz_pow ζ n
  rw [hζ, Derivation.map_one_eq_zero] at h1
  have h2 : ((n : ℕ) : Ω) * ζ ^ (n - 1) * D ζ = 0 := by
    have e : ((n : ℕ) : Ω) * ζ ^ (n - 1) * D ζ = n • ζ ^ (n - 1) • D ζ := by
      simp [nsmul_eq_mul, smul_eq_mul, _root_.mul_assoc]
    rw [e, ← h1]
  rcases mul_eq_zero.1 h2 with h | h
  · rcases mul_eq_zero.1 h with h' | h'
    · exact absurd h' (Nat.cast_ne_zero.2 hn)
    · exact absurd h' (pow_ne_zero _ h0)
  · exact h

theorem derivation_character_eq_zero {Ξ : Type} [AddCommGroup Ξ] [Finite Ξ] [CharZero Ω] (D : Derivation k Ω Ω)
    (ch : Multiplicative Ξ →* Ωˣ) (x : Multiplicative Ξ) : D ((ch x : Ωˣ) : Ω) = 0 := by
  haveI : Finite (Multiplicative Ξ) := inferInstanceAs (Finite Ξ)
  haveI : Fintype (Multiplicative Ξ) := Fintype.ofFinite (Multiplicative Ξ)
  refine derivation_rootOfUnity_eq_zero D (Fintype.card_ne_zero (α := Multiplicative Ξ)) ?_
  rw [← Units.val_pow_eq_pow_val, ← _root_.map_pow, pow_card_eq_one, _root_.map_one, Units.val_one]

theorem character_ofAdd_zero {Ξ : Type} [AddCommGroup Ξ] (ch : Multiplicative Ξ →* Ωˣ) :
    ((ch (Multiplicative.ofAdd (0 : Ξ)) : Ωˣ) : Ω) = 1 := by
  rw [ofAdd_zero, _root_.map_one, Units.val_one]

theorem character_ofAdd_add {Ξ : Type} [AddCommGroup Ξ] (ch : Multiplicative Ξ →* Ωˣ) (a b : Ξ) :
    ((ch (Multiplicative.ofAdd (a + b)) : Ωˣ) : Ω) =
      ((ch (Multiplicative.ofAdd a) : Ωˣ) : Ω) * ((ch (Multiplicative.ofAdd b) : Ωˣ) : Ω) := by
  rw [ofAdd_add, _root_.map_mul, Units.val_mul]

theorem isUnit_det_diagonal_units {n : ℕ} (v : Fin n → Ωˣ) : IsUnit (Matrix.diagonal (fun j => (v j : Ω))).det := by
  rw [Matrix.det_diagonal]
  exact isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun j _ => (v j).ne_zero)

theorem exists_symmetry_of_character [CharZero Ω] {Ξ : Type} [AddCommGroup Ξ] [Finite Ξ] {K : IntermediateField k Ω} (F : MonomialFrame K)
    (A : AlgebroidData k Ω) (N₁ N₂ : AlgebroidModule A) (degX : Fin A.ρ → Ξ) (degN : Fin N₂.rank → Ξ)
    (hanc : ∀ j, degX j ≠ 0 → A.basisAnchor j = 0) (hab : ∀ j, degX j ≠ 0 → ∀ i, A.boundaryCoeff j i = 0)
    (hB1 : ∀ j, degX j ≠ 0 → N₁.connMatrix j = 0)
    (hcst : ∀ a b m, A.structConst a b m ≠ 0 → degX m = degX a + degX b)
    (hB2 : ∀ j l l', degN l' ≠ degN l + degX j → N₂.connMatrix j l l' = 0)
    (chr : Multiplicative Ξ →* Ωˣ) :
    ∃ S : AlgebroidSymmetry N₁ N₂, S.IsSymmetry F ∧ S.fieldAut = AlgEquiv.refl ∧
      S.algebroidMatrix = Matrix.diagonal (fun j => ((chr (Multiplicative.ofAdd (degX j)) : Ωˣ) : Ω)) ∧ S.moduleMatrix₁ = 1 ∧
      S.moduleMatrix₂ = Matrix.diagonal (fun l => ((chr (Multiplicative.ofAdd (degN l)) : Ωˣ) : Ω)) := by
  set χ : Fin A.ρ → Ω := fun j => ((chr (Multiplicative.ofAdd (degX j)) : Ωˣ) : Ω) with hχ
  set ψ : Fin N₂.rank → Ω := fun l => ((chr (Multiplicative.ofAdd (degN l)) : Ωˣ) : Ω) with hψ
  let S : AlgebroidSymmetry N₁ N₂ := ⟨AlgEquiv.refl, Matrix.diagonal χ, 1, Matrix.diagonal ψ⟩
  have hact : ∀ X, S.actAlgebroid X = fun j => X j * χ j := fun X => by
    show (fun j => S.fieldAut (X j)) ᵥ* Matrix.diagonal χ = _
    funext j; rw [Matrix.vecMul_diagonal]; rfl
  have hact2 : ∀ w, S.actModule₂ w = fun l => w l * ψ l := fun w => by
    show (fun j => S.fieldAut (w j)) ᵥ* Matrix.diagonal ψ = _
    funext j; rw [Matrix.vecMul_diagonal]; rfl
  have hancχ : ∀ j, χ j • A.basisAnchor j = A.basisAnchor j := by
    intro j
    by_cases h : degX j = 0
    · simp [χ, h, character_ofAdd_zero]
    · simp [hanc j h]
  have habχ : ∀ j i, χ j * A.boundaryCoeff j i = A.boundaryCoeff j i := by
    intro j i
    by_cases h : degX j = 0
    · simp [χ, h, character_ofAdd_zero]
    · simp [hab j h i]
  have hB1χ : ∀ j, χ j • N₁.connMatrix j = N₁.connMatrix j := by
    intro j
    by_cases h : degX j = 0
    · simp [χ, h, character_ofAdd_zero]
    · simp [hB1 j h]
  have hhat' : ∀ X : Fin A.ρ → Ω, A.anchor (fun j => X j * χ j) = A.anchor X := by
    intro X
    simp only [AlgebroidData.anchor]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [SemigroupAction.mul_smul, hancχ]
  have hhat : ∀ X, A.anchor (S.actAlgebroid X) = A.anchor X := fun X => by rw [hact, hhat']
  have habar : ∀ X i, A.boundaryCoeffApply (S.actAlgebroid X) i = A.boundaryCoeffApply X i := by
    intro X i
    rw [hact]; simp only [AlgebroidData.boundaryCoeffApply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [_root_.mul_assoc, habχ]
  have hder : ∀ (D : Derivation k Ω Ω) j, D (χ j) = 0 := fun D j => derivation_character_eq_zero D chr _
  have hderψ : ∀ (D : Derivation k Ω Ω) l, D (ψ l) = 0 := fun D l => derivation_character_eq_zero D chr _
  refine ⟨S, ⟨fun a => rfl, isUnit_det_diagonal_units _, by simp [S], isUnit_det_diagonal_units _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    rfl, rfl, rfl, rfl⟩
  · intro X h; rw [hhat]; rfl
  · intro X Y
    rw [hact, hact, hact]
    funext m
    simp only [AlgebroidData.bracket]
    rw [hhat', hhat']
    have hX : ∀ Z : Fin A.ρ → Ω, A.anchor X (Z m * χ m) = χ m * A.anchor X (Z m) := fun Z => by
      rw [Derivation.leibniz, hder]; simp [smul_eq_mul]
    have hY : ∀ Z : Fin A.ρ → Ω, A.anchor Y (Z m * χ m) = χ m * A.anchor Y (Z m) := fun Z => by
      rw [Derivation.leibniz, hder]; simp [smul_eq_mul]
    rw [hX, hY]
    have hc : ∀ a b, X a * χ a * (Y b * χ b) * A.structConst a b m = X a * Y b * A.structConst a b m * χ m := by
      intro a b
      by_cases h0 : A.structConst a b m = 0
      · simp [h0]
      · rw [show χ m = χ a * χ b by simp only [χ]; rw [hcst a b m h0, character_ofAdd_add]]
        ring
    simp only [hc, ← Finset.sum_mul]
    ring
  · intro X; simp only [AlgebroidData.anchorOrder, hhat]
  · intro X; simp only [AlgebroidData.anchorOrderOnBase, hhat]
  · intro X
    simp only [AlgebroidData.horizontalOrder, AlgebroidData.anchorOrderOnBase, hhat, habar]
  · intro X w
    have hBX : N₁.connMatrixAt (S.actAlgebroid X) = N₁.connMatrixAt X := by
      rw [hact]; simp only [AlgebroidModule.connMatrixAt]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [SemigroupAction.mul_smul, hB1χ]
    simp [AlgebroidSymmetry.actModule₁, S, hhat, hBX]
  · intro X w
    rw [hact2, hact2, hhat]
    funext l'
    simp only [nablaVec, Pi.add_apply, AlgebroidModule.connMatrixAt, hact, Matrix.vecMul, dotProduct, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul]
    rw [Derivation.leibniz, hderψ]
    simp only [smul_zero, zero_add, smul_eq_mul]
    have hc : ∀ l j, w l * ψ l * (X j * χ j * N₂.connMatrix j l l') = w l * (X j * N₂.connMatrix j l l') * ψ l' := by
      intro l j
      by_cases h0 : N₂.connMatrix j l l' = 0
      · simp [h0]
      · have hd : degN l' = degN l + degX j := by
          by_contra hne; exact h0 (hB2 j l l' hne)
        rw [show ψ l' = ψ l * χ j by simp only [ψ, χ]; rw [hd, character_ofAdd_add]]
        ring
    simp only [Finset.mul_sum, hc, ← Finset.sum_mul]
    ring

end Foliation.AllRanks.Local.LieAlgebroid

namespace Foliation.AllRanks.Local.LieAlgebroid
open Curves.Local.Derivations Curves.Local.ThickTowers Curves.Local.NormalModule Splitting

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {σ : algClosureInCompletion K ≃ₐ[k] algClosureInCompletion K}

theorem symm_mem_decompositionGroup (hσ : σ ∈ decompositionGroup K) : σ.symm ∈ decompositionGroup K := by
  refine ⟨fun a ha => ?_, fun a => ?_⟩
  · have h := hσ.1 a ha
    calc σ.symm a = σ.symm (σ a) := by rw [h]
      _ = a := σ.symm_apply_apply a
  · have := hσ.2 (σ.symm a)
    rw [σ.apply_symm_apply] at this
    exact this.symm

theorem continuousExtensionMapsTo_symm {h h' : Ω} (H : ContinuousExtensionMapsTo K σ h h') : ContinuousExtensionMapsTo K σ.symm h' h := by
  intro ε hε
  obtain ⟨a, h1, h2⟩ := H ε hε
  exact ⟨σ a, h2, by rw [σ.symm_apply_apply]; exact h1⟩

noncomputable def continuousExtensionFun (hS : IsStandardSetup K) (hσ : σ ∈ decompositionGroup K) (h : Ω) : Ω :=
  Classical.choose (TerminalCase.exists_continuousExtensionMapsTo_of_isStandardSetup hS hσ h)

theorem continuousExtensionMapsTo_continuousExtensionFun (hS : IsStandardSetup K) (hσ : σ ∈ decompositionGroup K) (h : Ω) : ContinuousExtensionMapsTo K σ h (continuousExtensionFun hS hσ h) :=
  Classical.choose_spec (TerminalCase.exists_continuousExtensionMapsTo_of_isStandardSetup hS hσ h)

theorem continuousExtensionFun_eq (hS : IsStandardSetup K) (hσ : σ ∈ decompositionGroup K) {h h' : Ω} (H : ContinuousExtensionMapsTo K σ h h') : continuousExtensionFun hS hσ h = h' :=
  TerminalCase.continuousExtensionMapsTo_right_unique_of_mem_gdec hσ (continuousExtensionMapsTo_continuousExtensionFun hS hσ h) H

noncomputable def continuousExtension (hS : IsStandardSetup K) (hσ : σ ∈ decompositionGroup K) : Ω ≃ₐ[k] Ω :=
  AlgEquiv.ofBijective
    { toFun := continuousExtensionFun hS hσ
      map_one' := continuousExtensionFun_eq hS hσ (by simpa using gmaps_ka (σ := σ) (1 : algClosureInCompletion K))
      map_mul' := fun x y => continuousExtensionFun_eq hS hσ (gmaps_mul (continuousExtensionMapsTo_continuousExtensionFun hS hσ x) (continuousExtensionMapsTo_continuousExtensionFun hS hσ y))
      map_zero' := continuousExtensionFun_eq hS hσ (by simpa using gmaps_ka (σ := σ) (0 : algClosureInCompletion K))
      map_add' := fun x y => continuousExtensionFun_eq hS hσ (gmaps_add (continuousExtensionMapsTo_continuousExtensionFun hS hσ x) (continuousExtensionMapsTo_continuousExtensionFun hS hσ y))
      commutes' := fun c => continuousExtensionFun_eq hS hσ (by
        have := gmaps_ka (σ := σ) (algebraMap k (algClosureInCompletion K) c)
        rwa [AlgEquiv.commutes] at this) }
    ⟨fun x y hxy => by
      have H := gmaps_add (continuousExtensionMapsTo_continuousExtensionFun hS hσ x) (gmaps_neg (continuousExtensionMapsTo_continuousExtensionFun hS hσ y))
      simp only [AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at hxy
      rw [hxy, add_neg_cancel] at H
      have := gmaps_norm hσ H
      rw [norm_zero] at this
      exact sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact norm_eq_zero.1 this.symm),
     fun h' => by
      obtain ⟨y, hy⟩ := TerminalCase.exists_continuousExtensionMapsTo_of_isStandardSetup hS (symm_mem_decompositionGroup hσ) h'
      have := continuousExtensionMapsTo_symm hy
      rw [AlgEquiv.symm_symm] at this
      exact ⟨y, continuousExtensionFun_eq hS hσ this⟩⟩

theorem continuousExtensionMapsTo_continuousExtension (hS : IsStandardSetup K) (hσ : σ ∈ decompositionGroup K) (h : Ω) : ContinuousExtensionMapsTo K σ h (continuousExtension hS hσ h) := continuousExtensionMapsTo_continuousExtensionFun hS hσ h

theorem continuousExtension_coe_Ka (hS : IsStandardSetup K) (hσ : σ ∈ decompositionGroup K) (a : algClosureInCompletion K) : continuousExtension hS hσ (a : Ω) = ((σ a : algClosureInCompletion K) : Ω) :=
  continuousExtensionFun_eq hS hσ (gmaps_ka a)

theorem continuousExtension_eq_of_mem (hS : IsStandardSetup K) (hσ : σ ∈ decompositionGroup K) {c : Ω} (hc : c ∈ K) : continuousExtension hS hσ c = c := by
  have := continuousExtension_coe_Ka hS hσ ⟨c, Curves.Local.Derivations.le_relAlgClosure K hc⟩
  rw [hσ.1 _ hc] at this
  exact this

theorem norm_continuousExtension (hS : IsStandardSetup K) (hσ : σ ∈ decompositionGroup K) (h : Ω) : ‖continuousExtension hS hσ h‖ = ‖h‖ :=
  gmaps_norm hσ (continuousExtensionMapsTo_continuousExtension hS hσ h)

end Foliation.AllRanks.Local.LieAlgebroid

namespace Foliation.AllRanks.Local.LieAlgebroid
open Curves.Local.Derivations Curves.Local.ThickTowers Curves.Local.NormalModule Splitting Matrix

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem nablaVec_transport (sc : Ω ≃ₐ[k] Ω) (D D' : Derivation k Ω Ω) (hD : ∀ h, D' (sc h) = sc (D h)) {q : ℕ}
    (V B B' : Matrix (Fin q) (Fin q) Ω) (hrel : Statement.entrywiseDeriv D' V + V * B' = B.map sc * V) (w : Fin q → Ω) :
    nablaVec D' B' ((fun j => sc (w j)) ᵥ* V) = (fun j => sc (nablaVec D B w j)) ᵥ* V := by
  funext b
  have key : ∀ a, D' (V a b) = ∑ c, sc (B a c) * V c b - ∑ c, V a c * B' c b := by
    intro a
    have := congrArg (fun M => M a b) hrel
    simp only [Statement.entrywiseDeriv, Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply] at this
    rw [← this]; ring
  simp only [nablaVec, Pi.add_apply, Matrix.vecMul, dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, hD,
    _root_.map_add, _root_.map_mul, _root_.add_mul, Finset.sum_add_distrib, Finset.sum_mul, key, _root_.mul_sub, Finset.mul_sum,
    Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun x y => sc (w y) * V y x * B' x b)]
  rw [Finset.sum_comm (f := fun x y => sc (w y) * sc (B y x) * V x b)]
  have e1 : ∀ x y, sc (w x) * (V x y * B' y b) = sc (w x) * V x y * B' y b := fun _ _ => by ring
  have e2 : ∀ x y, sc (w x) * (sc (B x y) * V y b) = sc (w x) * sc (B x y) * V y b := fun _ _ => by ring
  simp only [e1, e2]
  have e3 : ∑ x, V x b * sc (D (w x)) = ∑ x, sc (D (w x)) * V x b := Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [e3]
  ring

end Foliation.AllRanks.Local.LieAlgebroid

namespace Foliation.AllRanks.Local.LieAlgebroid
open Curves.Local.Derivations Curves.Local.ThickTowers Curves.Local.NormalModule Splitting Matrix

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem nu_isometricEquiv (sc : Ω ≃ₐ[k] Ω) (hiso : ∀ a : Ω, ‖sc a‖ = ‖a‖) (a : Ω) : addVal (sc a) = addVal a := by
  by_cases h : a = 0
  · simp [h]
  · have h' : sc a ≠ 0 := by simpa using h
    rw [nu_eq_addValReal h, nu_eq_addValReal h', addValReal, addValReal, hiso]

theorem phi_conj_isometricEquiv (sc : Ω ≃ₐ[k] Ω) (hiso : ∀ a : Ω, ‖sc a‖ = ‖a‖) (θ θ' : Derivation k Ω Ω)
    (h : ∀ x, θ' (sc x) = sc (θ x)) : derivationOrder θ' = derivationOrder θ := by
  unfold derivationOrder
  apply le_antisymm
  · refine le_iInf₂ fun x hx => ?_
    have hx' : sc x ≠ 0 := by simpa using hx
    refine (iInf₂_le (sc x) hx').trans (le_of_eq ?_)
    rw [h, nu_isometricEquiv sc hiso, nu_isometricEquiv sc hiso]
  · refine le_iInf₂ fun y hy => ?_
    have hy' : sc.symm y ≠ 0 := by simpa using hy
    refine (iInf₂_le (sc.symm y) hy').trans (le_of_eq ?_)
    have e := h (sc.symm y)
    rw [sc.apply_symm_apply] at e
    rw [e, nu_isometricEquiv sc hiso, ← nu_isometricEquiv sc hiso (sc.symm y), sc.apply_symm_apply]

theorem derivationOrderOn_conj_isometricEquiv (sc : Ω ≃ₐ[k] Ω) (hiso : ∀ a : Ω, ‖sc a‖ = ‖a‖) (L : IntermediateField k Ω)
    (hL : ∀ a ∈ L, sc a ∈ L) (hL' : ∀ a ∈ L, sc.symm a ∈ L) (θ θ' : Derivation k Ω Ω)
    (h : ∀ x, θ' (sc x) = sc (θ x)) : derivationOrderOn L (fun a : L => θ' a) = derivationOrderOn L (fun a : L => θ a) := by
  unfold derivationOrderOn
  apply le_antisymm
  · refine le_iInf₂ fun x hx => ?_
    have hx' : (⟨sc x, hL x x.2⟩ : L) ≠ 0 := fun e => hx (Subtype.ext (by
      have := congrArg Subtype.val e; simpa using this))
    refine (iInf₂_le (⟨sc x, hL x x.2⟩ : L) hx').trans (le_of_eq ?_)
    show addVal (θ' (sc x)) - addVal (sc x) = _
    rw [h, nu_isometricEquiv sc hiso, nu_isometricEquiv sc hiso]
  · refine le_iInf₂ fun y hy => ?_
    have hy' : (⟨sc.symm y, hL' y y.2⟩ : L) ≠ 0 := fun e => hy (Subtype.ext (by
      have := congrArg Subtype.val e; simpa using this))
    refine (iInf₂_le (⟨sc.symm y, hL' y y.2⟩ : L) hy').trans (le_of_eq ?_)
    show addVal (θ (sc.symm y)) - addVal (sc.symm y) = addVal (θ' y) - addVal (y : Ω)
    have e := h (sc.symm y)
    rw [sc.apply_symm_apply] at e
    rw [e, nu_isometricEquiv sc hiso, ← nu_isometricEquiv sc hiso (sc.symm y), sc.apply_symm_apply]

theorem exists_symmetry_of_galois {K : IntermediateField k Ω} (F : MonomialFrame K) (A : AlgebroidData k Ω) (N₁ N₂ : AlgebroidModule A) (sc : Ω ≃ₐ[k] Ω)
    (hiso : ∀ a : Ω, ‖sc a‖ = ‖a‖) (hanc : ∀ j h, A.basisAnchor j (sc h) = sc (A.basisAnchor j h))
    (hcst : ∀ a b m, sc (A.structConst a b m) = A.structConst a b m) (hab : ∀ j i, sc (A.boundaryCoeff j i) = A.boundaryCoeff j i)
    (hB2 : ∀ j l l', sc (N₂.connMatrix j l l') = N₂.connMatrix j l l')
    (hL : ∀ a ∈ frameFieldAlgClosure F, sc a ∈ frameFieldAlgClosure F) (hL' : ∀ a ∈ frameFieldAlgClosure F, sc.symm a ∈ frameFieldAlgClosure F)
    (V₁ : Matrix (Fin N₁.rank) (Fin N₁.rank) Ω) (hV : IsUnit V₁.det)
    (hV₁ : ∀ j, Statement.entrywiseDeriv (A.basisAnchor j) V₁ + V₁ * N₁.connMatrix j = (N₁.connMatrix j).map sc * V₁) :
    ∃ S : AlgebroidSymmetry N₁ N₂, S.IsSymmetry F ∧ S.fieldAut = sc ∧ S.algebroidMatrix = 1 ∧ S.moduleMatrix₂ = 1 := by
  let S : AlgebroidSymmetry N₁ N₂ := ⟨sc, 1, V₁, 1⟩
  have hact : ∀ X, S.actAlgebroid X = fun j => sc (X j) := fun X => by
    show (fun j => sc (X j)) ᵥ* (1 : Matrix _ _ Ω) = _; rw [Matrix.vecMul_one]
  have hhat : ∀ X h, A.anchor (fun j => sc (X j)) (sc h) = sc (A.anchor X h) := by
    intro X h
    simp only [AlgebroidData.anchor, derivation_finset_sum_apply, Derivation.smul_apply, smul_eq_mul, map_sum, _root_.map_mul, hanc]
  have hhat' : ∀ X h, A.anchor (fun j => sc (X j)) h = sc (A.anchor X (sc.symm h)) := by
    intro X h
    have := hhat X (sc.symm h); rwa [sc.apply_symm_apply] at this
  have habar : ∀ X i, A.boundaryCoeffApply (fun j => sc (X j)) i = sc (A.boundaryCoeffApply X i) := by
    intro X i; simp only [AlgebroidData.boundaryCoeffApply, map_sum, _root_.map_mul, hab]
  have hact2 : ∀ v, S.actModule₂ v = fun l => sc (v l) := fun v => by
    show (fun j => sc (v j)) ᵥ* (1 : Matrix _ _ Ω) = _; rw [Matrix.vecMul_one]
  refine ⟨S, ⟨hiso, by simp [S], hV, by simp [S], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl⟩
  · intro X h; rw [hact]; exact hhat X h
  · intro X Y
    rw [hact, hact, hact]
    funext m
    simp only [AlgebroidData.bracket, _root_.map_add, _root_.map_sub, map_sum, _root_.map_mul, hcst, hhat]
  · intro X; rw [hact]; exact phi_conj_isometricEquiv sc hiso _ _ (hhat X)
  · intro X; rw [hact]; exact derivationOrderOn_conj_isometricEquiv sc hiso _ hL hL' _ _ (hhat X)
  · intro X
    rw [hact]
    simp only [AlgebroidData.horizontalOrder, AlgebroidData.anchorOrderOnBase]
    rw [derivationOrderOn_conj_isometricEquiv sc hiso _ hL hL' _ _ (hhat X)]
    congr 1
    refine iInf_congr fun i => ?_
    rw [habar X i, nu_isometricEquiv sc hiso]
  · intro X w
    rw [hact]
    have hBX : Statement.entrywiseDeriv (A.anchor (fun j => sc (X j))) V₁ + V₁ * N₁.connMatrixAt (fun j => sc (X j)) =
        (N₁.connMatrixAt X).map sc * V₁ := by
      ext a b
      have h := fun j => congrArg (fun M => M a b) (hV₁ j)
      simp only [Statement.entrywiseDeriv, Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply] at h
      have hj : ∀ j, A.basisAnchor j (V₁ a b) = ∑ c, sc (N₁.connMatrix j a c) * V₁ c b - ∑ c, V₁ a c * N₁.connMatrix j c b := by
        intro j; rw [← h j]; ring
      simp only [Statement.entrywiseDeriv, AlgebroidData.anchor, AlgebroidModule.connMatrixAt, Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, derivation_finset_sum_apply, Derivation.smul_apply, map_sum, _root_.map_mul, hj,
        _root_.mul_sub, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]
      have e1 : ∀ c x, V₁ a x * (sc (X c) * N₁.connMatrix c x b) = sc (X c) * (V₁ a x * N₁.connMatrix c x b) :=
        fun _ _ => by ring
      have e2 : ∀ x y, sc (X x) * (sc (N₁.connMatrix x a y) * V₁ y b) = sc (X x) * sc (N₁.connMatrix x a y) * V₁ y b :=
        fun _ _ => by ring
      simp only [e1, e2]
      rw [Finset.sum_comm (f := fun x i => sc (X i) * sc (N₁.connMatrix i a x) * V₁ x b)]
      ring
    exact nablaVec_transport sc (A.anchor X) _ (hhat X) V₁ (N₁.connMatrixAt X) _ hBX w
  · intro X w
    rw [hact, hact2, hact2]
    funext l'
    simp only [nablaVec, Pi.add_apply, AlgebroidModule.connMatrixAt, Matrix.vecMul, dotProduct,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, _root_.map_add, map_sum, _root_.map_mul, hB2, hhat]

end Foliation.AllRanks.Local.LieAlgebroid

namespace Foliation.AllRanks.Local.LieAlgebroid
open Curves.Local.Derivations Curves.Local.ThickTowers Curves.Local.NormalModule Splitting Polynomial

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def conjugateDerivation (e : Ω ≃ₐ[k] Ω) (D : Derivation k Ω Ω) : Derivation k Ω Ω :=
  Derivation.mk' (e.toLinearMap.comp ((D : Ω →ₗ[k] Ω).comp e.symm.toLinearMap)) (fun a b => by
    show e (D (e.symm (a * b))) = a • e (D (e.symm b)) + b • e (D (e.symm a))
    rw [_root_.map_mul, Derivation.leibniz, _root_.map_add, smul_eq_mul, smul_eq_mul, _root_.map_mul, _root_.map_mul, e.apply_symm_apply,
      e.apply_symm_apply, smul_eq_mul, smul_eq_mul])

theorem conjugateDerivation_apply (e : Ω ≃ₐ[k] Ω) (D : Derivation k Ω Ω) (h : Ω) : conjugateDerivation e D h = e (D (e.symm h)) := rfl

theorem boundedDerivation_comm_isometricEquiv [CharZero k] {K : IntermediateField k Ω} (hS : IsCompletedAlgClosureSetup K) (sc : Ω ≃ₐ[k] Ω)
    (hiso : ∀ a, ‖sc a‖ = ‖a‖) (hK : ∀ c ∈ K, sc c = c)
    (δ : Derivation k Ω Ω) (hδK : ∀ c ∈ K, δ c ∈ K) (C : ℝ) (hC0 : 0 < C) (hC : ∀ z, ‖δ z‖ ≤ C * ‖z‖) :
    ∀ h, δ (sc h) = sc (δ h) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hKs : ∀ c ∈ K, sc.symm c = c := fun c hc => by
    conv_lhs => rw [← hK c hc]
    exact sc.symm_apply_apply c
  let Δ : Derivation k Ω Ω := conjugateDerivation sc δ - δ
  have hΔK : ∀ c : K, Δ (algebraMap K Ω c) = 0 := by
    intro c
    show sc (δ (sc.symm (c : Ω))) - δ (c : Ω) = 0
    rw [hKs _ c.2, hK _ (hδK _ c.2), sub_self]
  have hΔKa : ∀ a ∈ algClosureInCompletion K, Δ a = 0 := by
    intro a ha
    have halg : IsAlgebraic K a := by
      have : a ∈ algebraicClosure K Ω := ha
      exact mem_algebraicClosure_iff.mp this
    exact derivation_eq_zero_of_isAlgebraic_of_kills_field (E := K) Δ hΔK halg
  have hbd : ∀ z, ‖Δ z‖ ≤ C * ‖z‖ := by
    intro z
    show ‖sc (δ (sc.symm z)) - δ z‖ ≤ C * ‖z‖
    have h1 : ‖sc.symm z‖ = ‖z‖ := by
      have := hiso (sc.symm z); rw [sc.apply_symm_apply] at this; exact this.symm
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (by rw [norm_neg]; exact hC z))
    rw [hiso, ← h1]; exact hC _
  have hΔ0 : ∀ h, Δ h = 0 := by
    intro h
    by_contra hne
    have hpos : 0 < ‖Δ h‖ := norm_pos_iff.2 hne
    obtain ⟨a, ha, hda⟩ := hS.dense_relAlgClosure.exists_dist_lt h (div_pos hpos (by linarith : (0 : ℝ) < C + 1))
    have e : Δ h = Δ (h - a) := by rw [_root_.map_sub, hΔKa a ha, sub_zero]
    have h2 := hbd (h - a)
    rw [← e, ← dist_eq_norm] at h2
    have h3 : C * dist h a < ‖Δ h‖ := by
      calc C * dist h a ≤ C * (‖Δ h‖ / (C + 1)) := by gcongr
        _ < ‖Δ h‖ := by
          rw [mul_div_assoc']
          rw [div_lt_iff₀ (by linarith)]
          nlinarith
    linarith
  intro h
  have := hΔ0 (sc h)
  change sc (δ (sc.symm (sc h))) - δ (sc h) = 0 at this
  rw [sc.symm_apply_apply, sub_eq_zero] at this
  exact this.symm

theorem relAlgClosure_mapsTo_of_fixes (L : IntermediateField k Ω) (sc : Ω ≃ₐ[k] Ω) (hfix : ∀ c ∈ L, sc c = c) :
    ∀ a ∈ relAlgClosure L, sc a ∈ relAlgClosure L := by
  intro a ha
  have halg : IsAlgebraic L a := by
    have : a ∈ algebraicClosure L Ω := ha
    exact mem_algebraicClosure_iff.mp this
  obtain ⟨p, hp0, hp⟩ := halg
  have key : ∀ q : L[X], aeval (sc a) q = sc (aeval a q) := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [_root_.map_add, _root_.map_add, _root_.map_add, hp, hq]
    | monomial n c =>
      rw [aeval_monomial, aeval_monomial, _root_.map_mul, _root_.map_pow]
      congr 1
      exact (hfix _ c.2).symm
  have : IsAlgebraic L (sc a) := ⟨p, hp0, by rw [key, hp, _root_.map_zero]⟩
  show sc a ∈ algebraicClosure L Ω
  exact mem_algebraicClosure_iff.mpr this

end Foliation.AllRanks.Local.LieAlgebroid

namespace Foliation.AllRanks.Local.LieAlgebroid
open Curves.Local.Derivations Curves.Local.ThickTowers Curves.Local.NormalModule Splitting

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

noncomputable section
section Act
variable (sc : Ω ≃ₐ[k] Ω) (σ : algClosureInCompletion K ≃ₐ[k] algClosureInCompletion K) (hsc : ∀ a : algClosureInCompletion K, sc (a : Ω) = ((σ a : algClosureInCompletion K) : Ω))
include hsc

theorem extension_symm_apply_galois_Ka (a : algClosureInCompletion K) : sc.symm ((σ a : algClosureInCompletion K) : Ω) = (a : Ω) := by
  rw [← hsc, sc.symm_apply_apply]

def galoisConjDerivation (θ : Derivation k (algClosureInCompletion K) Ω) : Derivation k (algClosureInCompletion K) Ω :=
  Derivation.mk' (sc.symm.toLinearMap.comp ((θ : algClosureInCompletion K →ₗ[k] Ω).comp σ.toLinearMap)) (fun a b => by
    show sc.symm (θ (σ (a * b))) = a • sc.symm (θ (σ b)) + b • sc.symm (θ (σ a))
    rw [map_mul, Derivation.leibniz, map_add]
    simp only [Algebra.smul_def, IntermediateField.algebraMap_apply, map_mul, extension_symm_apply_galois_Ka sc σ hsc])

theorem galoisConjDerivation_apply (θ : Derivation k (algClosureInCompletion K) Ω) (a : algClosureInCompletion K) : galoisConjDerivation sc σ hsc θ a = sc.symm (θ (σ a)) := rfl

def galoisActionOnForms (ω : DerivationDual k (algClosureInCompletion K) Ω) : DerivationDual k (algClosureInCompletion K) Ω where
  toFun θ := sc (ω (galoisConjDerivation sc σ hsc θ))
  map_add' θ θ' := by
    have : galoisConjDerivation sc σ hsc (θ + θ') = galoisConjDerivation sc σ hsc θ + galoisConjDerivation sc σ hsc θ' := by
      ext a; simp [galoisConjDerivation_apply]
    rw [this, map_add, map_add]
  map_smul' c θ := by
    have : galoisConjDerivation sc σ hsc (c • θ) = sc.symm c • galoisConjDerivation sc σ hsc θ := by
      ext a; simp [galoisConjDerivation_apply, Derivation.smul_apply, smul_eq_mul, map_mul]
    rw [this, map_smul, smul_eq_mul, map_mul, sc.apply_symm_apply, RingHom.id_apply, smul_eq_mul]

theorem galoisActionOnForms_apply (ω : DerivationDual k (algClosureInCompletion K) Ω) (θ : Derivation k (algClosureInCompletion K) Ω) :
    galoisActionOnForms sc σ hsc ω θ = sc (ω (galoisConjDerivation sc σ hsc θ)) := rfl

theorem galoisActionOnForms_add (ω ω' : DerivationDual k (algClosureInCompletion K) Ω) :
    galoisActionOnForms sc σ hsc (ω + ω') = galoisActionOnForms sc σ hsc ω + galoisActionOnForms sc σ hsc ω' := by
  ext θ; simp [galoisActionOnForms_apply]

theorem galoisActionOnForms_smul (c : Ω) (ω : DerivationDual k (algClosureInCompletion K) Ω) :
    galoisActionOnForms sc σ hsc (c • ω) = sc c • galoisActionOnForms sc σ hsc ω := by
  ext θ; simp [galoisActionOnForms_apply, map_mul]

theorem galoisActionOnForms_sum {ι : Type*} (s : Finset ι) (c : ι → Ω) (om : ι → DerivationDual k (algClosureInCompletion K) Ω) :
    galoisActionOnForms sc σ hsc (∑ i ∈ s, c i • om i) = ∑ i ∈ s, sc (c i) • galoisActionOnForms sc σ hsc (om i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext θ; simp [galoisActionOnForms_apply]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, galoisActionOnForms_add, galoisActionOnForms_smul, ih]

theorem galoisActionOnForms_mem_normalSubmodule (hiso : ∀ a : Ω, ‖sc a‖ = ‖a‖) (hDD : ∀ θ : Derivation k Ω Ω, θ ∈ Curves.Local.Derivations.boundedDerivations k Ω ↔ IsBoundedDerivation θ)
    (ω : DerivationDual k (algClosureInCompletion K) Ω) (hω : ω ∈ normalSubmodule K) : galoisActionOnForms sc σ hsc ω ∈ normalSubmodule K := by
  unfold normalSubmodule at *
  rw [Submodule.mem_dualAnnihilator] at *
  rintro _ ⟨θ, hθ, rfl⟩
  have hiso' : ∀ a : Ω, ‖sc.symm a‖ = ‖a‖ := fun a => by
    have := hiso (sc.symm a); rw [sc.apply_symm_apply] at this; exact this.symm
  have hc : conjugateDerivation sc.symm θ ∈ Curves.Local.Derivations.boundedDerivations k Ω := by
    have hθ' : θ ∈ Curves.Local.Derivations.boundedDerivations k Ω := hθ
    rw [hDD] at hθ' ⊢
    unfold IsBoundedDerivation at hθ' ⊢
    rwa [phi_conj_isometricEquiv sc.symm hiso' θ (conjugateDerivation sc.symm θ) (fun x => by
      rw [conjugateDerivation_apply, AlgEquiv.symm_symm, sc.apply_symm_apply])]
  have e : galoisConjDerivation sc σ hsc (derivationRestrictKa K θ) = derivationRestrictKa K (conjugateDerivation sc.symm θ) := by
    ext a
    rw [galoisConjDerivation_apply, derivationRestrictKa_apply, derivationRestrictKa_apply, conjugateDerivation_apply, AlgEquiv.symm_symm, hsc]
  rw [galoisActionOnForms_apply, e, hω _ ⟨_, hc, rfl⟩, map_zero]

theorem galoisActionOnForms_lieDeriv {D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)} {Dh : Derivation k Ω Ω} (hext : ExtendsDerivation D Dh)
    (hcomm : ∀ h, Dh (sc h) = sc (Dh h)) (ω : DerivationDual k (algClosureInCompletion K) Ω) :
    galoisActionOnForms sc σ hsc (lieDeriv hext ω) = lieDeriv hext (galoisActionOnForms sc σ hsc ω) := by
  have hcomm' : ∀ h, Dh (sc.symm h) = sc.symm (Dh h) := fun h => by
    have := hcomm (sc.symm h); rw [sc.apply_symm_apply] at this
    rw [this, sc.symm_apply_apply]
  have hDσ : ∀ a : algClosureInCompletion K, ((D (σ a) : algClosureInCompletion K) : Ω) = ((σ (D a) : algClosureInCompletion K) : Ω) := by
    intro a
    have e1 : Dh ((σ a : algClosureInCompletion K) : Ω) = ((D (σ a) : algClosureInCompletion K) : Ω) := hext (σ a)
    have e2 : Dh (a : Ω) = ((D a : algClosureInCompletion K) : Ω) := hext a
    rw [← e1, ← hsc, hcomm, e2, hsc]
  have hb : ∀ θ, derivationBracket hext (galoisConjDerivation sc σ hsc θ) = galoisConjDerivation sc σ hsc (derivationBracket hext θ) := by
    intro θ
    ext a
    rw [derivationBracket_apply, galoisConjDerivation_apply, galoisConjDerivation_apply, galoisConjDerivation_apply, derivationBracket_apply, map_sub, hcomm']
    congr 2
    congr 1
    exact Subtype.ext (hDσ a).symm
  ext θ
  rw [galoisActionOnForms_apply, lieDeriv_apply, lieDeriv_apply, galoisActionOnForms_apply, galoisActionOnForms_apply, map_sub, hcomm, hb]

end Act
end

end Foliation.AllRanks.Local.LieAlgebroid

namespace Foliation.AllRanks.Local.LieAlgebroid
open Curves.Local.Derivations Curves.Local.ThickTowers Curves.Local.NormalModule Splitting

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

theorem extension_symm_coe_Ka_eq (sc : Ω ≃ₐ[k] Ω) (σ : algClosureInCompletion K ≃ₐ[k] algClosureInCompletion K) (hsc : ∀ a : algClosureInCompletion K, sc (a : Ω) = ((σ a : algClosureInCompletion K) : Ω)) :
    ∀ a : algClosureInCompletion K, sc.symm (a : Ω) = ((σ.symm a : algClosureInCompletion K) : Ω) := fun a => by
  have := hsc (σ.symm a); rw [σ.apply_symm_apply] at this
  rw [← this, sc.symm_apply_apply]

theorem galoisActionOnForms_symm_apply (sc : Ω ≃ₐ[k] Ω) (σ : algClosureInCompletion K ≃ₐ[k] algClosureInCompletion K) (hsc : ∀ a : algClosureInCompletion K, sc (a : Ω) = ((σ a : algClosureInCompletion K) : Ω))
    (ω : DerivationDual k (algClosureInCompletion K) Ω) :
    galoisActionOnForms sc.symm σ.symm (extension_symm_coe_Ka_eq sc σ hsc) (galoisActionOnForms sc σ hsc ω) = ω := by
  ext θ
  rw [galoisActionOnForms_apply, galoisActionOnForms_apply]
  have e : galoisConjDerivation sc σ hsc (galoisConjDerivation sc.symm σ.symm (extension_symm_coe_Ka_eq sc σ hsc) θ) = θ := by
    ext a
    rw [galoisConjDerivation_apply, galoisConjDerivation_apply, σ.symm_apply_apply, AlgEquiv.symm_symm, sc.symm_apply_apply]
  rw [e, sc.symm_apply_apply]

theorem exists_firstNormal_symmetryMatrix (sc : Ω ≃ₐ[k] Ω) (σ : algClosureInCompletion K ≃ₐ[k] algClosureInCompletion K) (hsc : ∀ a : algClosureInCompletion K, sc (a : Ω) = ((σ a : algClosureInCompletion K) : Ω))
    (hiso : ∀ a : Ω, ‖sc a‖ = ‖a‖) (hDD : ∀ θ : Derivation k Ω Ω, θ ∈ Curves.Local.Derivations.boundedDerivations k Ω ↔ IsBoundedDerivation θ)
    {ρ c2 : ℕ} {anc : Fin ρ → Derivation k Ω Ω} (hcomm : ∀ j h, anc j (sc h) = sc (anc j h))
    {om : Fin c2 → DerivationDual k (algClosureInCompletion K) Ω} (hom : ∀ a, om a ∈ normalSubmodule K) (hli : LinearIndependent Ω om)
    (hspan : ∀ ω ∈ normalSubmodule K, ω ∈ Submodule.span Ω (Set.range om))
    {B1 : Fin ρ → Matrix (Fin c2) (Fin c2) Ω}
    (hB1 : ∀ j, ∃ (Dj : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)) (hext : ExtendsDerivation Dj (anc j)),
      ∀ a, lieDeriv hext (om a) = ∑ b, B1 j a b • om b) :
    ∃ V : Matrix (Fin c2) (Fin c2) Ω, IsUnit V.det ∧ ∀ j, Statement.entrywiseDeriv (anc j) V + V * B1 j = (B1 j).map sc * V := by
  have hiso' : ∀ a : Ω, ‖sc.symm a‖ = ‖a‖ := fun a => by
    have := hiso (sc.symm a); rw [sc.apply_symm_apply] at this; exact this.symm
  have hs : ∀ a, ∃ c : Fin c2 → Ω, ∑ b, c b • om b = galoisActionOnForms sc σ hsc (om a) := fun a =>
    (Submodule.mem_span_range_iff_exists_fun Ω).1 (hspan _ (galoisActionOnForms_mem_normalSubmodule sc σ hsc hiso hDD _ (hom a)))
  choose V0 hV using hs
  let V : Matrix (Fin c2) (Fin c2) Ω := V0
  have hs' : ∀ a, ∃ c : Fin c2 → Ω, ∑ b, c b • om b = galoisActionOnForms sc.symm σ.symm (extension_symm_coe_Ka_eq sc σ hsc) (om a) :=
    fun a => (Submodule.mem_span_range_iff_exists_fun Ω).1
      (hspan _ (galoisActionOnForms_mem_normalSubmodule sc.symm σ.symm (extension_symm_coe_Ka_eq sc σ hsc) hiso' hDD _ (hom a)))
  choose W0 hW using hs'
  let W : Matrix (Fin c2) (Fin c2) Ω := W0
  refine ⟨V, ?_, ?_⟩
  · have hVW : V.map sc.symm * W = 1 := by
      ext a c
      have h1 := galoisActionOnForms_symm_apply sc σ hsc (om a)
      rw [← hV a, galoisActionOnForms_sum] at h1
      simp only [← hW, Finset.smul_sum, smul_smul] at h1
      rw [Finset.sum_comm] at h1
      simp only [← Finset.sum_smul] at h1
      have h2 : om a = ∑ c, (1 : Matrix (Fin c2) (Fin c2) Ω) a c • om c := by
        simp [Matrix.one_apply]
      rw [h2] at h1
      have := congrFun (coefficients_eq_of_linearIndependent hli h1) c
      rw [Matrix.mul_apply]
      simpa [Matrix.map_apply] using this
    have hd := congrArg Matrix.det hVW
    rw [Matrix.det_mul, Matrix.det_one] at hd
    have hne : (V.map sc.symm).det ≠ 0 := left_ne_zero_of_mul_eq_one hd
    have e : sc.symm V.det = (V.map sc.symm).det := by
      rw [AlgEquiv.map_det]; rfl
    rw [← e] at hne
    exact isUnit_iff_ne_zero.2 (fun h0 => hne (by rw [h0, map_zero]))
  · intro j
    obtain ⟨Dj, hext, hL⟩ := hB1 j
    ext a c
    have h1 := galoisActionOnForms_lieDeriv sc σ hsc hext (hcomm j) (om a)
    rw [hL, galoisActionOnForms_sum, ← hV a, lieDeriv_coordinates om hext (B1 j) hL] at h1
    simp only [← hV, Finset.smul_sum, smul_smul] at h1
    rw [Finset.sum_comm] at h1
    simp only [← Finset.sum_smul] at h1
    have := congrFun (coefficients_eq_of_linearIndependent hli h1) c
    simp only [Statement.entrywiseDeriv, Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply]
    rw [← this]

end Foliation.AllRanks.Local.LieAlgebroid

namespace Foliation.AllRanks.Local.LieAlgebroid
open Curves.Local.Derivations Curves.Local.ThickTowers Curves.Local.NormalModule Statement.RationalCharts Slicing LieAlgebroid Splitting

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

theorem finite_kummerGradingGroup_of_isValid (D : UniformizationData k Ω E) (n ρ : ℕ) (hv : D.IsValid n ρ) : Finite (KummerGradingGroup D) := by
  have hc : D.IsValidWithoutDensity n ρ := And.left hv
  obtain ⟨hm, hGO, hnG, -⟩ := hc.isWeakKummerData
  have hOK : D.localRing ≤ D.K.toSubalgebra := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨a, b, -, rfl⟩
    exact (div_mem (hc.A_subset_K a.2) (hc.A_subset_K b.2) : (a : E) / (b : E) ∈ D.K)
  have hsing : ∀ i : Fin D.numBoundary, ((Pi.single i (D.rootOrder : ℤ) : Fin D.numBoundary → ℤ)) ∈ rationalExponents D := by
    intro i
    apply AddSubgroup.subset_closure
    show laurentMonomial D.n (Pi.single i (D.rootOrder : ℤ)) ∈ D.K
    have : laurentMonomial D.n (Pi.single i (D.rootOrder : ℤ)) = D.G i := by
      unfold laurentMonomial
      rw [Finset.prod_eq_single i (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ i) h)]
      simp [hnG i]
    rw [this]; exact hOK (hGO i)
  let f : (Fin D.numBoundary → Fin D.rootOrder) → KummerGradingGroup D := fun c => QuotientAddGroup.mk (fun i => ((c i : ℕ) : ℤ))
  haveI : NeZero D.rootOrder := ⟨hm.ne'⟩
  refine Finite.of_surjective f ?_
  intro q
  induction q using QuotientAddGroup.induction_on with
  | H β =>
    refine ⟨fun i => ⟨(β i % (D.rootOrder : ℤ)).toNat, ?_⟩, ?_⟩
    · have h0 := Int.emod_nonneg (β i) (by exact_mod_cast hm.ne' : (D.rootOrder : ℤ) ≠ 0)
      have h1 := Int.emod_lt_of_pos (β i) (by exact_mod_cast hm : (0 : ℤ) < D.rootOrder)
      omega
    · apply (QuotientAddGroup.eq).mpr
      have key : -(fun i => (((⟨(β i % (D.rootOrder : ℤ)).toNat, by
          have h1 := Int.emod_lt_of_pos (β i) (by exact_mod_cast hm : (0 : ℤ) < D.rootOrder)
          have h0 := Int.emod_nonneg (β i) (by exact_mod_cast hm.ne' : (D.rootOrder : ℤ) ≠ 0)
          omega⟩ : Fin D.rootOrder) : ℕ) : ℤ)) + β =
          ∑ i, (β i / (D.rootOrder : ℤ)) • (Pi.single i (D.rootOrder : ℤ) : Fin D.numBoundary → ℤ) := by
        funext j
        simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single j (fun b _ hb => by simp [Ne.symm hb])
          (fun h => absurd (Finset.mem_univ j) h)]
        simp only [Pi.single_eq_same]
        have h0 := Int.emod_nonneg (β j) (by exact_mod_cast hm.ne' : (D.rootOrder : ℤ) ≠ 0)
        have e1 := Int.emod_def (β j) (D.rootOrder : ℤ)
        rw [Int.toNat_of_nonneg h0]
        linarith
      rw [key]
      exact AddSubgroup.sum_mem _ (fun i _ => AddSubgroup.zsmul_mem _ (hsing i) _)

end Foliation.AllRanks.Local.LieAlgebroid

namespace Foliation.AllRanks.Local.LieAlgebroid
open Curves.Local.Derivations Curves.Local.ThickTowers Curves.Local.NormalModule Statement.RationalCharts Slicing LieAlgebroid Splitting

def ResidueStructureConstantsGraded : Prop :=
  ∀ (k Ω E : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
    [Algebra k E] (n ρ : ℕ) (D : UniformizationData k Ω E) (ch : FrameAndBasisChoice D ρ), ch.IsAdmissible n → ImageLiesInContinuous D →
    ∀ cst : Fin ρ → Fin ρ → Fin ρ → Ω, IsResidueStructureConstants D ch.basis cst →
      ∀ a b m, cst a b m ≠ 0 → ch.basisDegreeClass m = ch.basisDegreeClass a + ch.basisDegreeClass b

theorem symmetries_of_bracket_and_gradings (h2 : ResidueLieAlgebroidStructure.{u}) (hgc : ResidueStructureConstantsGraded.{u}) (hgb : ConnectionResidueMatricesGraded.{u}) :
    ResidueDataSymmetries.{u} := by
  intro k Ω E _ _ _ _ _ _ _ n ρ D ch hok hcont
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have hfin := finite_kummerGradingGroup_of_isValid D n ρ hok.isValid
  have hv : D.IsValidWithoutGoodOrDensity n ρ := hok.isValid.1.toIsValidWithoutGoodOrDensity
  have hstd := hok.isStandardFrame
  have hS : IsStandardSetup D.residueField := hstd.1
  have h15 : MaxThickTowerDerivationStructure D.residueField ch.frameOfResidueField :=
    (allStatements_of_std D.residueField ch.frameOfResidueField hstd).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hDDiff : ∀ θ : Derivation k Ω Ω, θ ∈ Curves.Local.Derivations.boundedDerivations k Ω ↔ IsBoundedDerivation θ := h15.2.2.2.2.2.1
  refine ⟨hfin, fun bd hbd => ⟨?_, ?_⟩⟩
  · intro σ hσ
    have hancd := hbd.isResidueDerivation
    have hDD : ∀ j, bd.anchor j ∈ Curves.Local.Derivations.boundedDerivations k Ω := fun j => (hancd j).1
    let sc := continuousExtension hS hσ
    have hiso : ∀ a : Ω, ‖sc a‖ = ‖a‖ := norm_continuousExtension hS hσ
    have hfix : ∀ c ∈ D.residueField, sc c = c := fun c hc => continuousExtension_eq_of_mem hS hσ hc
    have hanc : ∀ j h, bd.anchor j (sc h) = sc (bd.anchor j h) := by
      intro j
      obtain ⟨C, hC0, hC⟩ := exists_norm_bound_of_mem_boundedDerivations (F := ch.frameOfResidueField) h15 (bd.anchor j) (hDD j)
      exact boundedDerivation_comm_isometricEquiv hS.2.2 sc hiso hfix (bd.anchor j) (TerminalCase.anchor_maps_KT hv (hok.isHomogeneousBasis.inTTxi j) (hancd j))
        C hC0 hC
    have hcst : ∀ a b m, sc (bd.structureConstants a b m) = bd.structureConstants a b m := by
      intro a b m
      obtain ⟨c, -, -, hR⟩ := hbd.isStructureConstants a b
      exact hfix _ (isResidue_mem_KT (hR m))
    have hab : ∀ j i, sc (bd.boundaryCoefficients j i) = bd.boundaryCoefficients j i := fun j i => hfix _ (isResidue_mem_KT (hbd.isBoundaryCoefficients j i))
    have hB2 : ∀ j l l', sc (bd.secondConnectionMatrix j l l') = bd.secondConnectionMatrix j l l' := by
      intro j l l'
      obtain ⟨b, -, -, hR⟩ := hbd.isSecondConnection j l
      exact hfix _ (isResidue_mem_KT (hR l'))
    have hK0 : ∀ c ∈ frameField ch.frameOfResidueField, c ∈ D.residueField := by
      intro c hc
      have hle : frameField ch.frameOfResidueField ≤ D.residueField := by
        unfold frameField
        rw [IntermediateField.adjoin_le_iff]
        rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
        · exact hstd.2.valueCoord_mem i
        · exact hstd.2.residueCoord_mem i
      exact hle hc
    have hL : ∀ a ∈ frameFieldAlgClosure ch.frameOfResidueField, sc a ∈ frameFieldAlgClosure ch.frameOfResidueField :=
      relAlgClosure_mapsTo_of_fixes (frameField ch.frameOfResidueField) sc (fun c hc => hfix c (hK0 c hc))
    have hL' : ∀ a ∈ frameFieldAlgClosure ch.frameOfResidueField, sc.symm a ∈ frameFieldAlgClosure ch.frameOfResidueField :=
      relAlgClosure_mapsTo_of_fixes (frameField ch.frameOfResidueField) sc.symm (fun c hc => by
        conv_lhs => rw [← hfix c (hK0 c hc)]
        exact sc.symm_apply_apply c)
    obtain ⟨V, hV, hVrel⟩ := exists_firstNormal_symmetryMatrix sc σ (continuousExtension_coe_Ka hS hσ) hiso hDDiff hanc hok.isFirstNormalBasis.1 hok.isFirstNormalBasis.2.1
      hok.isFirstNormalBasis.2.2 hbd.isFirstConnection
    obtain ⟨S, hSym, hsc, hU, hV2⟩ := exists_symmetry_of_galois ch.frameOfResidueField bd.toAlgebroid bd.firstNormalModule bd.secondNormalModule sc hiso hanc hcst hab hB2 hL hL' V hV hVrel
    exact ⟨S, hSym, hU, hV2, fun h => hsc ▸ continuousExtensionMapsTo_continuousExtension hS hσ h⟩
  · intro chr
    haveI := hfin
    have hancd := hbd.isResidueDerivation
    have hDD : ∀ j, bd.anchor j ∈ Curves.Local.Derivations.boundedDerivations k Ω := fun j => (hancd j).1
    obtain ⟨-, -, -, hrest, -⟩ := h2 k Ω E n ρ D ch hok hcont
    have hdeg := (hrest bd.anchor bd.structureConstants bd.boundaryCoefficients hancd hbd.isStructureConstants hbd.isBoundaryCoefficients).2.2.2.2.2.2.2.2
    have hB10 : ∀ j, ch.basisDegreeClass j ≠ 0 → bd.firstConnectionMatrix j = 0 := by
      intro j hj
      have hg : ∑ i, (Pi.single j (1 : Ω) : Fin ρ → Ω) i • bd.anchor i = 0 := by
        rw [Finset.sum_eq_single j (fun i _ hi => by simp [Pi.single_apply, hi]) (by simp)]
        simp [(hdeg j hj).1]
      have := firstConnection_zero_of_hat_zero hDD hok.isFirstNormalBasis.1 hok.isFirstNormalBasis.2.1 hbd.isFirstConnection _ hg
      rwa [Finset.sum_eq_single j (fun i _ hi => by simp [Pi.single_apply, hi]) (by simp),
        Pi.single_eq_same, one_smul] at this
    exact exists_symmetry_of_character ch.frameOfResidueField bd.toAlgebroid bd.firstNormalModule bd.secondNormalModule ch.basisDegreeClass ch.complementDegreeClass (fun j hj => (hdeg j hj).1)
      (fun j hj => (hdeg j hj).2) hB10 (hgc k Ω E n ρ D ch hok hcont bd.structureConstants hbd.isStructureConstants)
      (hgb k Ω E n ρ D ch hok hcont bd.secondConnectionMatrix hbd.isSecondConnection) chr

end Foliation.AllRanks.Local.LieAlgebroid

namespace Foliation.AllRanks.Local.LieAlgebroid

theorem symmetries_of_gradings (h2 : ResidueLieAlgebroidStructure.{u}) (hgc : ResidueStructureConstantsGraded.{u}) (hgb : ConnectionResidueMatricesGraded.{u}) : ResidueDataSymmetries.{u} :=
  symmetries_of_bracket_and_gradings h2 hgc hgb

end Foliation.AllRanks.Local.LieAlgebroid
