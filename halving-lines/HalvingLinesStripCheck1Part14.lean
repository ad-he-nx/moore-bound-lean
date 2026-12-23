module

public import HalvingLinesStripData1

@[expose] public section


namespace HalvingLines
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem stripCertificate1_chunk112 : stripCertificateChunkCheck30 1 stripCertificate1 28672 = true := by
  decide +kernel

theorem stripCertificate1_chunk113 : stripCertificateChunkCheck30 1 stripCertificate1 28928 = true := by
  decide +kernel

theorem stripCertificate1_chunk114 : stripCertificateChunkCheck30 1 stripCertificate1 29184 = true := by
  decide +kernel

theorem stripCertificate1_chunk115 : stripCertificateChunkCheck30 1 stripCertificate1 29440 = true := by
  decide +kernel

theorem stripCertificate1_chunk116 : stripCertificateChunkCheck30 1 stripCertificate1 29696 = true := by
  decide +kernel

theorem stripCertificate1_chunk117 : stripCertificateChunkCheck30 1 stripCertificate1 29952 = true := by
  decide +kernel

theorem stripCertificate1_chunk118 : stripCertificateChunkCheck30 1 stripCertificate1 30208 = true := by
  decide +kernel

theorem stripCertificate1_chunk119 : stripCertificateChunkCheck30 1 stripCertificate1 30464 = true := by
  decide +kernel

end HalvingLines
