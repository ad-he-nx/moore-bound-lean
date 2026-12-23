module

public import HalvingLinesStripData1

@[expose] public section


namespace HalvingLines
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem stripCertificate1_chunk16 : stripCertificateChunkCheck30 1 stripCertificate1 4096 = true := by
  decide +kernel

theorem stripCertificate1_chunk17 : stripCertificateChunkCheck30 1 stripCertificate1 4352 = true := by
  decide +kernel

theorem stripCertificate1_chunk18 : stripCertificateChunkCheck30 1 stripCertificate1 4608 = true := by
  decide +kernel

theorem stripCertificate1_chunk19 : stripCertificateChunkCheck30 1 stripCertificate1 4864 = true := by
  decide +kernel

theorem stripCertificate1_chunk20 : stripCertificateChunkCheck30 1 stripCertificate1 5120 = true := by
  decide +kernel

theorem stripCertificate1_chunk21 : stripCertificateChunkCheck30 1 stripCertificate1 5376 = true := by
  decide +kernel

theorem stripCertificate1_chunk22 : stripCertificateChunkCheck30 1 stripCertificate1 5632 = true := by
  decide +kernel

theorem stripCertificate1_chunk23 : stripCertificateChunkCheck30 1 stripCertificate1 5888 = true := by
  decide +kernel

end HalvingLines
