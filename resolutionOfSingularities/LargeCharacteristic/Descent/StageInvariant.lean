import LargeCharacteristic.Descent.InvariantOfLocalRing
import LargeCharacteristic.GaugeFacts

noncomputable section

namespace LargeCharacteristic

namespace Descent

open IsLocalRing

universe u

variable {k : Type u} [Field k] {d : ℕ} {p : ℕ} [Fact p.Prime] [CharP k p]

def stageInvariant (g : Gauge (d + 2)) (hg : g.Good p) : StageInvariant k d where
  mu := fun O => muOf O
  inv := fun O => invOf g O
  ideal := fun O => idealOf g O
  centre := fun O => centreOf g O
  den := den g
  one_le_mu := by
    intro O _ _ hO
    have := hO.isLocalRing
    have := hO.essFiniteType
    have := Algebra.EssFiniteType.isNoetherianRing k O
    show 1 ≤ muOf O
    rw [muOf_eq]
    exact one_le_mu p hO
  den_pos := den_pos g
  centre_isPrime := by
    intro O _ _ hO
    have := hO.isLocalRing
    have := hO.essFiniteType
    have := Algebra.EssFiniteType.isNoetherianRing k O
    show (centreOf g O).IsPrime
    rw [centreOf_eq]
    exact (descentAt g hg hO).centre_isPrime
  ideal_primary := by
    intro O _ _ hO a ha ha' s x hs hsx
    have := hO.isLocalRing
    have := hO.essFiniteType
    have := Algebra.EssFiniteType.isNoetherianRing k O
    change s ∉ centreOf g O at hs
    change s * x ∈ idealOf g O a at hsx
    change x ∈ idealOf g O a
    rw [centreOf_eq] at hs
    rw [idealOf_eq] at hsx ⊢
    have hdesc := descentAt g hg hO
    rcases (Ideal.isPrimary_iff.mp (hdesc.ideal_isPrimary a ha ha')).2
      (show x * s ∈ ideal g O a by rwa [mul_comm]) with h | h
    · exact h
    · rw [hdesc.radical_ideal a ha ha'] at h
      exact absurd h hs
  map_algEquiv := by
    intro O O' _ _ _ _ φ hO
    have := hO.isLocalRing
    have := hO.essFiniteType
    have := Algebra.EssFiniteType.isNoetherianRing k O
    have : Nontrivial O' := φ.injective.nontrivial
    have : IsLocalRing O' := IsLocalRing.of_surjective' (φ : O →+* O') φ.surjective
    have : IsNoetherianRing O' := isNoetherianRing_of_ringEquiv O φ.toRingEquiv
    obtain ⟨h1, h2, h3, h4⟩ := congr_ringEquiv g φ.toRingEquiv
    show muOf O' = muOf O ∧ invOf g O' = invOf g O ∧
      (∀ a : ℝ, 0 < a → a ≤ 1 → idealOf g O' a = (idealOf g O a).map φ) ∧
        centreOf g O' = (centreOf g O).map φ
    rw [muOf_eq, muOf_eq, invOf_eq, invOf_eq, idealOf_eq, idealOf_eq, centreOf_eq, centreOf_eq]
    exact ⟨h1, h2, fun a _ _ => h3 a, h4⟩
  delta := by
    intro O _ _ hO y _
    have := hO.isLocalRing
    have := hO.essFiniteType
    have := Algebra.EssFiniteType.isNoetherianRing k O
    have hdesc := descentAt g hg hO
    show ioValue (muOf O) (invOf g O) ≤
        ioValue (muOf (Localization.AtPrime y)) (invOf g (Localization.AtPrime y)) ∧
      (ioValue (muOf (Localization.AtPrime y)) (invOf g (Localization.AtPrime y)) =
        ioValue (muOf O) (invOf g O) ↔ centreOf g O ≤ y) ∧
      (centreOf g O ≤ y → ∀ a : ℝ, 0 < a → a ≤ 1 →
        idealOf g (Localization.AtPrime y) a =
          (idealOf g O a).map (algebraMap O (Localization.AtPrime y)))
    rw [muOf_eq, muOf_eq, invOf_eq, invOf_eq, centreOf_eq, idealOf_eq, idealOf_eq]
    exact ⟨hdesc.io_le y, hdesc.io_eq_iff y, fun hy a ha ha' => hdesc.ideal_localization y hy a ha ha'⟩
  reg := by
    intro O _ _ hO
    have := hO.isLocalRing
    have := hO.essFiniteType
    have := Algebra.EssFiniteType.isNoetherianRing k O
    show muOf O = 1 ↔ IsRegularLocalRing O
    rw [muOf_eq]
    exact mu_eq_one_iff p hO
  sep := by
    intro O _ _ _ hO P _ hP
    have := hO.essFiniteType
    have := Algebra.EssFiniteType.isNoetherianRing k O
    obtain ⟨h1, h2, -⟩ := polynomial_localization g hg hO (descentAt g hg hO) P hP
    show ioValue (muOf (Localization.AtPrime P)) (invOf g (Localization.AtPrime P)) =
        ioValue (muOf O) (invOf g O) ∧
      ∀ a : ℝ, 0 < a → a ≤ 1 →
        idealOf g (Localization.AtPrime P) a =
          (idealOf g O a).map (algebraMap O (Localization.AtPrime P))
    rw [muOf_eq, muOf_eq, invOf_eq, invOf_eq, idealOf_eq, idealOf_eq]
    exact ⟨h1, h2⟩
  lift := by
    intro O _ _ _ hO
    have := hO.essFiniteType
    have := Algebra.EssFiniteType.isNoetherianRing k O
    obtain ⟨m, e, f, x, Y, u, w, h⟩ := exists_lift g hg hO (descentAt g hg hO)
    refine ⟨m, e, f, x, Y, u, w, ?_⟩
    show IsInvariantLift (muOf O) (idealOf g O) (centreOf g O) x Y u w
    rw [muOf_eq, idealOf_eq, centreOf_eq]
    exact h
  den_spec := by
    intro O _ _ _ hO m e f x Y u w h j
    have := hO.essFiniteType
    have := Algebra.EssFiniteType.isNoetherianRing k O
    change IsInvariantLift (muOf O) (idealOf g O) (centreOf g O) x Y u w at h
    show ∃ z : ℤ, (den g (invOf g O) : ℚ) * w j = z
    rw [muOf_eq, idealOf_eq, centreOf_eq] at h
    rw [invOf_eq]
    exact den_spec g hg hO (descentAt g hg hO) x Y u w h j
  gen := by
    intro B _ _ hB q _ hq
    have := hB
    have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
    have hdq : DescentAt g (Localization.AtPrime q) := descentAt g hg hq
    obtain ⟨s₁, hs₁, H₁⟩ := generic_mu_le g hg hB q hq hdq
    obtain ⟨s₂, hs₂, H₂⟩ := generic_inv_ge g hg hB q hq hdq
    refine ⟨s₁ * s₂, fun h => (Ideal.IsPrime.mem_or_mem ‹q.IsPrime› h).elim hs₁ hs₂, ?_⟩
    intro z _ hqz hz hzE
    have hz₁ : s₁ ∉ z := fun h => hz (Ideal.mul_mem_right _ _ h)
    have hz₂ : s₂ ∉ z := fun h => hz (Ideal.mul_mem_left _ _ h)
    show ioValue (muOf (Localization.AtPrime z)) (invOf g (Localization.AtPrime z)) =
      ioValue (muOf (Localization.AtPrime q)) (invOf g (Localization.AtPrime q))
    rw [muOf_eq, muOf_eq, invOf_eq, invOf_eq]
    exact ioValue_eq_of_le (io_atPrime_le_of_le g q z hqz (descentAt g hg hzE)).1
      (H₁ z hqz hz₁ hzE) (H₂ z hqz hz₂ hzE)
  vertex := by
    intro O _ _ _ hO hdim hμ m e f x Y u N n hN hL q₁ _ hhom hT hm hxy
    have := hO.essFiniteType
    have := Algebra.EssFiniteType.isNoetherianRing k O
    have := vertexAlgebra_isNoetherianRing x Y N n
    change 1 < muOf O at hμ
    change IsInvariantLift (muOf O) (idealOf g O) (centreOf g O) x Y u
      (fun j => (n j : ℚ) / N) at hL
    show ioValue (muOf O) (invOf g O) <
      ioValue (muOf (Localization.AtPrime q₁)) (invOf g (Localization.AtPrime q₁))
    rw [muOf_eq] at hμ
    rw [muOf_eq, idealOf_eq, centreOf_eq] at hL
    rw [muOf_eq, muOf_eq, invOf_eq, invOf_eq]
    obtain ⟨hprime, hE, -⟩ := vertexIdeal_isPrime_and_eftLocal x Y u N n g hO hdim hN hL
    have hle := le_vertexIdeal x Y u N n g hN hL q₁ hhom hT hm
    exact vertex_io_lt x Y u N n g hg hO hdim hμ hN hL (descentAt g hg hE) q₁ hle hxy
  acc := by
    intro μ₀ s hs hmono
    refine acc_inv (k := k) g hg μ₀ s (fun i => ?_) hmono
    obtain ⟨O, i₁, i₂, hO, hmu, hinv⟩ := hs i
    have := hO.isLocalRing
    have := hO.essFiniteType
    have := Algebra.EssFiniteType.isNoetherianRing k O
    change muOf O ≤ μ₀ at hmu
    change invOf g O = s i at hinv
    rw [muOf_eq] at hmu
    rw [invOf_eq] at hinv
    exact ⟨O, i₁, inferInstance, inferInstance, i₂, hO, hmu, hinv⟩

theorem exists_stageInvariant (d : ℕ) :
    ∃ p₀ : ℕ, ∀ p : ℕ, p.Prime → p₀ ≤ p →
      ∀ (k : Type u) [Field k] [CharP k p], Nonempty (StageInvariant k d) := by
  obtain ⟨g, p₀, hp⟩ := Gauge.exists_good (d + 2)
  refine ⟨p₀, fun p hp' hle k _ _ => ?_⟩
  have : Fact p.Prime := ⟨hp'⟩
  exact ⟨stageInvariant (k := k) g (hp p hle)⟩

end Descent

end LargeCharacteristic

end
