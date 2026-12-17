import Desingularization.FunctorialResolution.IntegralClosurePowers.AffineBlowupChartOpens
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.Blowup

noncomputable section

universe u

namespace Desingularization.FunctorialResolution.IntegralClosurePowers

structure BlowupChartData {S B : Scheme.{u}} (b : B ⟶ S) (K : S.IdealSheafData) (U : S.affineOpens) where
  chartOpen : Γ(S, U) → B.Opens
  chartOpen_le : ∀ a, chartOpen a ≤ b ⁻¹ᵁ (U : S.Opens)
  isAffineOpen_chartOpen : ∀ a ∈ K.ideal U, IsAffineOpen (chartOpen a)
  exists_mem_chartOpen : ∀ G : Set Γ(S, U), Ideal.span G = K.ideal U → ∀ x : B, x ∈ b ⁻¹ᵁ (U : S.Opens) →
    ∃ a ∈ G, x ∈ chartOpen a
  appLE_mem_nonZeroDivisors : ∀ a ∈ K.ideal U, b.appLE U (chartOpen a) (chartOpen_le a) a ∈ nonZeroDivisors Γ(B, chartOpen a)
  appLE_dvd : ∀ a ∈ K.ideal U, ∀ k ∈ K.ideal U, ∃ t, b.appLE U (chartOpen a) (chartOpen_le a) a * t = b.appLE U (chartOpen a) (chartOpen_le a) k
  exists_pow_mul_eq : ∀ a ∈ K.ideal U, ∀ y : Γ(B, chartOpen a), ∃ (n : ℕ) (r : Γ(S, U)), r ∈ K.ideal U ^ n ∧
    b.appLE U (chartOpen a) (chartOpen_le a) a ^ n * y = b.appLE U (chartOpen a) (chartOpen_le a) r
  basicOpen_le_chartOpen : ∀ a ∈ K.ideal U, B.basicOpen (b.app U a) ≤ chartOpen a
  basicOpen_le_chartOpen_of_mul_eq : ∀ a ∈ K.ideal U, ∀ a' ∈ K.ideal U, ∀ t : Γ(B, chartOpen a'),
    b.appLE U (chartOpen a') (chartOpen_le a') a' * t = b.appLE U (chartOpen a') (chartOpen_le a') a → B.basicOpen t ≤ chartOpen a

private noncomputable def chartIndexOf {R : Type u} [CommRing R] (I : Ideal R) (a : R) : ↥I :=
  haveI := Classical.propDecidable (a ∈ I)
  if ha : a ∈ I then ⟨a, ha⟩ else 0

private theorem chartIndexOf_elim {R : Type u} [CommRing R] (I : Ideal R) {a : R} (ha : a ∈ I)
    (P : ↥I → Prop) (h : P ⟨a, ha⟩) : P (chartIndexOf I a) := by
  have e : chartIndexOf I a = ⟨a, ha⟩ := dif_pos ha
  exact e ▸ h

theorem nonempty_blowupChartData {S B : Scheme.{u}} {b : B ⟶ S} {K : S.IdealSheafData} (hb : Desingularization.Blowup.IsBlowupAlongIdealSheaf b K)
    (U : S.affineOpens) : Nonempty (BlowupChartData b K U) := by
  obtain ⟨ιY, hιY, hrange, hcomm⟩ := exists_affineBlowup_openImmersion hb U.2
  haveI := hιY
  refine ⟨{ chartOpen := fun a => ιY ''ᵁ (affineBlowupChart (K.ideal U) (chartIndexOf (K.ideal U) a) ''ᵁ ⊤)
            chartOpen_le := fun a => blowupChart_le_preimage hrange _
            isAffineOpen_chartOpen := fun a _ => blowupChart_isAffineOpen _
            exists_mem_chartOpen := ?_
            appLE_mem_nonZeroDivisors := fun a ha => chartIndexOf_elim (K.ideal U) ha
              (fun c => b.appLE U (ιY ''ᵁ (affineBlowupChart (K.ideal U) c ''ᵁ ⊤))
                (blowupChart_le_preimage hrange _) a ∈
                  nonZeroDivisors Γ(B, ιY ''ᵁ (affineBlowupChart (K.ideal U) c ''ᵁ ⊤)))
              (blowupChart_appLE_mem_nonZeroDivisors U.2 hcomm _ _)
            appLE_dvd := fun a ha k hk => chartIndexOf_elim (K.ideal U) ha
              (fun c => ∃ t, b.appLE U (ιY ''ᵁ (affineBlowupChart (K.ideal U) c ''ᵁ ⊤))
                (blowupChart_le_preimage hrange _) a * t =
                  b.appLE U (ιY ''ᵁ (affineBlowupChart (K.ideal U) c ''ᵁ ⊤))
                    (blowupChart_le_preimage hrange _) k)
              (blowupChart_appLE_dvd U.2 hcomm _ _ k hk)
            exists_pow_mul_eq := fun a ha => chartIndexOf_elim (K.ideal U) ha
              (fun c => ∀ y : Γ(B, ιY ''ᵁ (affineBlowupChart (K.ideal U) c ''ᵁ ⊤)),
                ∃ (n : ℕ) (r : Γ(S, U)), r ∈ K.ideal U ^ n ∧
                  b.appLE U (ιY ''ᵁ (affineBlowupChart (K.ideal U) c ''ᵁ ⊤))
                    (blowupChart_le_preimage hrange _) a ^ n * y =
                  b.appLE U (ιY ''ᵁ (affineBlowupChart (K.ideal U) c ''ᵁ ⊤))
                    (blowupChart_le_preimage hrange _) r)
              (fun y => blowupChart_exists_pow_mul_eq U.2 hcomm _ _ y)
            basicOpen_le_chartOpen := fun a ha => chartIndexOf_elim (K.ideal U) ha
              (fun c => B.basicOpen (b.app U a) ≤ ιY ''ᵁ (affineBlowupChart (K.ideal U) c ''ᵁ ⊤))
              (blowupChart_basicOpen_le U.2 hcomm hrange a ha)
            basicOpen_le_chartOpen_of_mul_eq := fun a ha a' ha' => chartIndexOf_elim (K.ideal U) ha'
              (fun c => ∀ t : Γ(B, ιY ''ᵁ (affineBlowupChart (K.ideal U) c ''ᵁ ⊤)),
                b.appLE U (ιY ''ᵁ (affineBlowupChart (K.ideal U) c ''ᵁ ⊤))
                  (blowupChart_le_preimage hrange _) a' * t =
                b.appLE U (ιY ''ᵁ (affineBlowupChart (K.ideal U) c ''ᵁ ⊤))
                  (blowupChart_le_preimage hrange _) a →
                B.basicOpen t ≤ ιY ''ᵁ (affineBlowupChart (K.ideal U) (chartIndexOf (K.ideal U) a) ''ᵁ ⊤))
              (fun t ht => chartIndexOf_elim (K.ideal U) ha
                (fun c => B.basicOpen t ≤ ιY ''ᵁ (affineBlowupChart (K.ideal U) c ''ᵁ ⊤))
                (blowupChart_basicOpen_le_of_mul_eq U.2 hcomm _ _ a ha t ht)) }⟩
  intro G hG x hx
  obtain ⟨a, haG, ha, hxa⟩ := blowupChart_exists_mem hrange G hG x hx
  exact ⟨a, haG, chartIndexOf_elim (K.ideal U) ha
    (fun c => x ∈ ιY ''ᵁ (affineBlowupChart (K.ideal U) c ''ᵁ ⊤)) hxa⟩

end Desingularization.FunctorialResolution.IntegralClosurePowers
