import Mathlib

open Matrix ComplexOrder

-- Source (Sec. 1): a density operator is positive semidefinite of trace one.
def sltIsDensity {n : Type*} [Fintype n] (ρ : Matrix n n ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

-- A CPTP map in Kraus form Λ(X) = ∑ₗ Kₗ X Kₗ†, with ∑ₗ Kₗ† Kₗ = I (Choi–Kraus).
def sltKraus {n : Type*} [Fintype n] {m : ℕ} (K : Fin m → Matrix n n ℂ)
    (X : Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ l, K l * X * (K l)ᴴ

def sltIsTP {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ}
    (K : Fin m → Matrix n n ℂ) : Prop :=
  ∑ l, (K l)ᴴ * K l = 1

-- Proposition (prop:record): an orthogonal correct/error record (an orthogonal
-- projection P supporting both τⱼ, with I - P supporting both ηⱼ) gives a CPTP
-- map fixing both τⱼ and sending both ηⱼ to any chosen density operator ω.
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (P τ₀ τ₁ η₀ η₁ ω : Matrix (Fin n) (Fin n) ℂ),
    P * P = P → Pᴴ = P →
    sltIsDensity τ₀ → sltIsDensity τ₁ → sltIsDensity η₀ → sltIsDensity η₁ →
    sltIsDensity ω →
    P * τ₀ * P = τ₀ → P * τ₁ * P = τ₁ →
    (1 - P) * η₀ * (1 - P) = η₀ → (1 - P) * η₁ * (1 - P) = η₁ →
    ∃ (m : ℕ) (K : Fin m → Matrix (Fin n) (Fin n) ℂ), sltIsTP K ∧
      sltKraus K τ₀ = τ₀ ∧ sltKraus K τ₁ = τ₁ ∧
      sltKraus K η₀ = ω ∧ sltKraus K η₁ = ω
